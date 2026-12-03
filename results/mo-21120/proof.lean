import OMAStatements.S_mo_21120

namespace OMA.Mo21120

open S_mo_21120

def HasCertificate (θ : System) : Prop :=
  ∃ h : MvPolynomial (Fin θ.1) ℤ,
    ∀ p : Fin θ.1 → ℝ, p ∈ solutionSet θ.2 →
      0 < h.eval₂ (Int.castRingHom ℝ) p ∧ h.eval₂ (Int.castRingHom ℝ) p < 1

lemma polynomial_as_terms {n : ℕ} (h : MvPolynomial (Fin n) ℤ) :
    ∃ terms : List (ℤ × List (Fin n)), ∀ p : Fin n → ℝ,
      polynomialValue terms p = h.eval₂ (Int.castRingHom ℝ) p := by
  induction h using MvPolynomial.induction_on with
  | C a =>
      refine ⟨[(a, [])], fun p => ?_⟩
      rw [MvPolynomial.eval₂_C]
      simp [polynomialValue]
  | add h g ihh ihg =>
      obtain ⟨th, hh⟩ := ihh
      obtain ⟨tg, hg⟩ := ihg
      refine ⟨th ++ tg, fun p => ?_⟩
      simp only [MvPolynomial.eval₂_add, ← hh p, ← hg p,
        polynomialValue, List.map_append, List.sum_append]
  | mul_X h i ih =>
      obtain ⟨ts, ht⟩ := ih
      refine ⟨ts.map (fun t => (t.1, t.2 ++ [i])), fun p => ?_⟩
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← ht p]
      clear ht
      induction ts with
      | nil => simp [polynomialValue]
      | cons a ts ih =>
          simp only [polynomialValue, List.map_cons, List.map_append, List.prod_append,
            List.prod_cons, List.map_nil, List.prod_nil, List.sum_cons, mul_one] at ih ⊢
          rw [ih]
          ring

abbrev Poly (ι : Type*) := MvPolynomial ι ℤ

def atPoint {ι : Type*} (p : ι → ℝ) : Poly ι →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) p

lemma atPoint_X {ι : Type*} (p : ι → ℝ) (i : ι) : atPoint p (MvPolynomial.X i) = p i :=
  MvPolynomial.eval₂_X _ _ _

abbrev JoinVar (ι κ : Type*) := Option (ι ⊕ ι ⊕ κ)

def joinPoint {ι κ R : Type*} [CommRing R] (a b : ι → R) (v : κ → R) (t : R) : JoinVar ι κ → R
  | none => t
  | some (Sum.inl i) => (1-t) * a i
  | some (Sum.inr (Sum.inl i)) => t * b i
  | some (Sum.inr (Sum.inr i)) => t * (1-t) * v i

lemma homogenizeBlock {ι ν : Type*} (h : Poly ι) (s : Poly ν) (X : ι → Poly ν) :
    ∃ (d : ℕ) (g : Poly ν), ∀ (p : ν → ℝ) (a : ι → ℝ),
      (∀ i, atPoint p (X i) = atPoint p s * a i) →
      atPoint p g = atPoint p s ^ d * atPoint a h := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, MvPolynomial.C c, fun p a _ => ?_⟩
    simp [atPoint]
  | add h k ih ik =>
    obtain ⟨d, g, hg⟩ := ih
    obtain ⟨e, f, hf⟩ := ik
    refine ⟨d+e, g*s^e+f*s^d, fun p a ha => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hg p a ha, hf p a ha, map_add, pow_add]
    ring
  | mul_X h i ih =>
    obtain ⟨d, g, hg⟩ := ih
    refine ⟨d+1, g*X i, fun p a ha => ?_⟩
    rw [map_mul, hg p a ha, ha, map_mul, atPoint_X, pow_succ]
    ring

-- Coprimality of the two scale factors extends compatible endpoint polynomials to every ray.
lemma extendCompatible {ι κ : Type*} (h k : Poly ι) :
    ∃ H : Poly (JoinVar ι κ), ∀ a b : ι → ℝ, ∀ v : κ → ℝ, ∀ t : ℝ,
      (atPoint a h = atPoint b k ∨ t = 0) →
      atPoint (joinPoint a b v t) H = atPoint a h := by
  let T : Poly (JoinVar ι κ) := MvPolynomial.X none
  let L : ι → Poly (JoinVar ι κ) := fun i => MvPolynomial.X (some (Sum.inl i))
  let R : ι → Poly (JoinVar ι κ) := fun i => MvPolynomial.X (some (Sum.inr (Sum.inl i)))
  obtain ⟨d, g, hg⟩ := homogenizeBlock h (1-T) L
  obtain ⟨e, f, hf⟩ := homogenizeBlock k T R
  have hc : IsCoprime (1-T) T := ⟨1, 1, by ring⟩
  obtain ⟨u, w, huw⟩ := (show IsCoprime ((1-T)^(d+1)) (T^(e+1)) from hc.pow)
  refine ⟨u*((1-T)*g)+w*(T*f), fun a b v t hab => ?_⟩
  let E := atPoint (joinPoint a b v t)
  have hl (i : ι) : E (L i) = E (1-T) * a i := by
    change atPoint _ (MvPolynomial.X _) = atPoint _ (1-T) * _
    rw [atPoint_X, map_sub, map_one, show atPoint _ T = t from atPoint_X _ _]
    rfl
  have hr (i : ι) : E (R i) = E T * b i := by
    change atPoint _ (MvPolynomial.X _) = atPoint _ (MvPolynomial.X _) * _
    rw [atPoint_X, atPoint_X]
    rfl
  have he := congrArg E huw
  simp only [map_add, map_mul, map_pow, map_one, pow_succ] at he
  change E _ = _
  simp only [map_add, map_mul]
  have hg' : E g = E (1-T)^d * atPoint a h := hg _ a hl
  have hf' : E f = E T^e * atPoint b k := hf _ b hr
  rw [hg', hf']
  change E u * (E (1-T) * (E (1-T)^d * atPoint a h)) +
    E w * (E T * (E T^e * atPoint b k)) = _
  rcases hab with hab|rfl
  · rw [← hab]
    linear_combination atPoint a h * he
  · have hT : E T = 0 := atPoint_X _ _
    rw [hT] at he ⊢
    linear_combination atPoint a h * he

open Filter in
lemma equalEndpointsOfBounded {ι κ : Type*} (H : Poly (JoinVar ι κ))
    (a b : ι → ℝ) (v : κ → ℝ) (j : ℝ)
    (hb : ∀ t : ℝ, 2 < t → |atPoint (joinPoint a b v t) H| < 1) :
    atPoint (joinPoint a b v 0) H = atPoint (joinPoint a b v j) H := by
  let coords : JoinVar ι κ → Polynomial ℝ
    | none => Polynomial.X
    | some (Sum.inl i) => (1-Polynomial.X) * Polynomial.C (a i)
    | some (Sum.inr (Sum.inl i)) => Polynomial.X * Polynomial.C (b i)
    | some (Sum.inr (Sum.inr i)) => Polynomial.X * (1-Polynomial.X) * Polynomial.C (v i)
  let f := H.eval₂ (Int.castRingHom (Polynomial ℝ)) coords
  have hev (t : ℝ) : f.eval t = atPoint (joinPoint a b v t) H := by
    change Polynomial.evalRingHom t f = _
    rw [show Polynomial.evalRingHom t f =
      H.eval₂ ((Polynomial.evalRingHom t).comp (Int.castRingHom (Polynomial ℝ)))
        (⇑(Polynomial.evalRingHom t) ∘ coords) from MvPolynomial.eval₂_comp_left _ _ _ _]
    unfold atPoint
    change H.eval₂ _ _ = H.eval₂ _ _
    congr 1
    · exact Subsingleton.elim _ _
    · funext i
      rcases i with _|i
      · simp [coords, joinPoint]
      rcases i with i|i
      · simp [coords, joinPoint]
      rcases i with i|i <;> simp [coords, joinPoint] <;> ring
  rw [← hev, ← hev]
  have hd : f.natDegree = 0 := by
    by_contra hn
    have hg := Polynomial.tendsto_abv_atTop abs f
      (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn))
      (show Tendsto (abs ∘ id : ℝ → ℝ) atTop atTop from tendsto_abs_atTop_atTop)
    have hlarge : ∀ᶠ t : ℝ in atTop, 1 < |f.eval t| := hg.eventually_gt_atTop 1
    obtain ⟨t, ht, hbad⟩ := ((eventually_gt_atTop (2 : ℝ)).and hlarge).exists
    exact (not_lt_of_ge (hb t ht).le) (hev t ▸ hbad)
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd
  rw [← hc]
  simp


noncomputable def substitute {ι κ : Type*} (f : ι → Poly κ) : Poly ι →+* Poly κ :=
  MvPolynomial.eval₂Hom MvPolynomial.C f

lemma eval_substitute {ι κ : Type*} (u : κ → ℝ) (f : ι → Poly κ) (h : Poly ι) :
    atPoint u (substitute f h) = atPoint (fun i => atPoint u (f i)) h := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [substitute, atPoint]
  | add h g ih ig => simp only [map_add, ih, ig]
  | mul_X h i ih =>
    rw [map_mul, map_mul, map_mul, ih, atPoint_X]
    have hx : substitute f (MvPolynomial.X i) = f i := MvPolynomial.eval₂_X _ _ _
    rw [hx]

noncomputable def endpointRestriction {ι κ : Type*} (t : ℤ) : Poly (JoinVar ι κ) →+* Poly ι :=
  substitute (joinPoint MvPolynomial.X MvPolynomial.X (fun _ => 0) (MvPolynomial.C t))

lemma eval_leftRestriction {ι κ : Type*} (H : Poly (JoinVar ι κ))
    (a b : ι → ℝ) (v : κ → ℝ) :
    atPoint a (endpointRestriction 0 H) = atPoint (joinPoint a b v 0) H := by
  unfold endpointRestriction
  rw [eval_substitute]
  congr 2
  funext i
  rcases i with _|i
  · simp [joinPoint, atPoint]
  rcases i with i|i
  · simp [joinPoint, atPoint_X]
  rcases i with i|i <;> simp [joinPoint]

lemma eval_rightRestriction {ι κ : Type*} (H : Poly (JoinVar ι κ))
    (a b : ι → ℝ) (v : κ → ℝ) :
    atPoint b (endpointRestriction 1 H) = atPoint (joinPoint a b v 1) H := by
  unfold endpointRestriction
  rw [eval_substitute]
  congr 2
  funext i
  rcases i with _|i
  · simp [joinPoint, atPoint]
  rcases i with i|i
  · simp [joinPoint]
  rcases i with i|i <;> simp [joinPoint, atPoint_X]

def CertOn {ι : Type*} (S : Set (ι → ℝ)) : Prop :=
  ∃ h : Poly ι, ∀ p ∈ S, 0 < atPoint p h ∧ atPoint p h < 1

structure Chart (ι κ : Type*) where
  left : ι → Poly κ
  right : ι → Poly κ

noncomputable def endpoints {ι κ : Type*} (f : ι → Poly κ) (u : κ → ℝ) : ι → ℝ :=
  fun i => atPoint u (f i)

def labeledRays {ι κ : Type*} (C : Set (Chart ι κ)) (B : Set (κ → ℝ))
    (test : ι → ℝ) : Set (JoinVar ι κ → ℝ) :=
  {p | p = joinPoint test test (fun _ => 0) 0 ∨
    ∃ c ∈ C, ∃ u ∈ B, ∃ t : ℝ, 2 ≤ t ∧
      p = joinPoint (endpoints c.left u) (endpoints c.right u) u t}

lemma certOn_rays_iff {ι κ : Type*} (C : Set (Chart ι κ)) (B : Set (κ → ℝ))
    (test : ι → ℝ) :
    CertOn (labeledRays C B test) ↔ ∃ h k : Poly ι,
      (0 < atPoint test h ∧ atPoint test h < 1) ∧
      ∀ c ∈ C, ∀ u ∈ B,
        atPoint (endpoints c.left u) h = atPoint (endpoints c.right u) k ∧
        0 < atPoint (endpoints c.left u) h ∧ atPoint (endpoints c.left u) h < 1 := by
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨endpointRestriction 0 H, endpointRestriction 1 H, ?_, ?_⟩
    · rw [eval_leftRestriction H test test (fun _ => 0)]
      exact hH _ (Or.inl rfl)
    · intro c hc u hu
      let a := endpoints c.left u
      let b := endpoints c.right u
      have hbd (t : ℝ) (ht : 2 ≤ t) := hH _ (Or.inr ⟨c, hc, u, hu, t, ht, rfl⟩)
      change atPoint a _ = atPoint b _ ∧ 0 < atPoint a _ ∧ atPoint a _ < 1
      rw [eval_leftRestriction H a b u, eval_rightRestriction H a b u]
      have hconst (j : ℝ) : atPoint (joinPoint a b u 0) H = atPoint (joinPoint a b u j) H := by
        apply equalEndpointsOfBounded
        intro t ht
        rw [abs_of_pos (hbd t ht.le).1]
        exact (hbd t ht.le).2
      refine ⟨hconst 1, ?_⟩
      rw [hconst 2]
      exact hbd 2 (by norm_num)
  · rintro ⟨h, k, ht, hc⟩
    obtain ⟨H, hH⟩ := extendCompatible (κ := κ) h k
    refine ⟨H, fun p hp => ?_⟩
    rcases hp with rfl | ⟨c, hc', u, hu, t, _, rfl⟩
    · rw [hH _ _ _ _ (Or.inr rfl)]
      exact ht
    · obtain ⟨he, hbounds⟩ := hc c hc' u hu
      rw [hH _ _ _ _ (Or.inl he)]
      exact hbounds

lemma poly_eq_of_box {ι : Type*} (p q : Poly ι) (D : ι → Set ℝ)
    (hD : ∀ i, (D i).Infinite)
    (h : ∀ x ∈ Set.univ.pi D, atPoint x p = atPoint x q) : p = q := by
  apply MvPolynomial.map_injective (Int.castRingHom ℝ) (by exact Int.cast_injective)
  apply MvPolynomial.funext_set D hD
  intro x hx
  rw [← MvPolynomial.eval₂_eq_eval_map, ← MvPolynomial.eval₂_eq_eval_map]
  exact h x hx

def splitPoint {ι R : Type*} (w : R) (u : ι → R) : Option ι → R
  | none => w
  | some i => u i

noncomputable def extendChart {ι κ : Type*} (f : ι → Poly κ) : Option ι → Poly (Option κ) :=
  splitPoint (MvPolynomial.X none) (fun i => substitute (fun j => MvPolynomial.X (some j)) (f i))

noncomputable def liftChart {ι κ : Type*} (c : Chart ι κ) : Chart (Option ι) (Option κ) :=
  ⟨extendChart c.left, extendChart c.right⟩

lemma endpoints_extend {ι κ : Type*} (f : ι → Poly κ) (u : Option κ → ℝ) :
    endpoints (extendChart f) u =
      splitPoint (u none) (endpoints f (fun i => u (some i))) := by
  funext i
  cases i with
  | none => exact atPoint_X _ _
  | some i =>
    change atPoint u (substitute _ _) = _
    rw [eval_substitute]
    simp only [atPoint_X]
    rfl

noncomputable def rayIntervals {κ : Type*} : Option κ → Set ℝ :=
  splitPoint (Set.Icc (1/2) (3/4)) (fun _ => Set.Icc (-1) 1)

lemma rayIntervals_infinite {κ : Type*} (i : Option κ) : (rayIntervals i).Infinite := by
  cases i <;> apply Set.Icc_infinite <;> norm_num

noncomputable def specializeMarker {ι : Type*} (w : ℤ) : Poly (Option ι) →+* Poly ι :=
  substitute (splitPoint (MvPolynomial.C w) MvPolynomial.X)

lemma eval_specializeMarker {ι : Type*} (x : ι → ℝ) (w : ℤ) (p : Poly (Option ι)) :
    atPoint x (specializeMarker w p) = atPoint (splitPoint (w : ℝ) x) p := by
  unfold specializeMarker
  rw [eval_substitute]
  congr 2
  funext i
  cases i with
  | none => exact MvPolynomial.eval₂_C _ _ _
  | some i => exact atPoint_X _ _

def Compatible {ι κ : Type*} (C : Set (Chart ι κ)) (h k : Poly ι) : Prop :=
  ∀ c ∈ C, substitute c.left h = substitute c.right k

def chartSet {ι κ : Type*} (C : Set (Chart ι κ)) (test : ι → ℝ) :=
  labeledRays (liftChart '' C) (Set.univ.pi rayIntervals) (splitPoint 0 test)

lemma compatibleOfCertificate {ι κ : Type*} (C : Set (Chart ι κ)) (test : ι → ℝ)
    (hc : CertOn (chartSet C test)) :
    ∃ h k : Poly ι, (0 < atPoint test h ∧ atPoint test h < 1) ∧ Compatible C h k := by
  obtain ⟨h, k, ht, hC⟩ := (certOn_rays_iff _ _ _).mp hc
  refine ⟨specializeMarker 0 h, specializeMarker 0 k, ?_, ?_⟩
  · simpa only [eval_specializeMarker, Int.cast_zero] using ht
  intro c hc
  have he : substitute (extendChart c.left) h = substitute (extendChart c.right) k := by
    apply poly_eq_of_box _ _ rayIntervals rayIntervals_infinite
    intro x hx
    rw [eval_substitute, eval_substitute]
    exact (hC (liftChart c) ⟨c, hc, rfl⟩ x hx).1
  apply poly_eq_of_box _ _ (fun _ => Set.univ) (fun _ => Set.infinite_univ)
  intro x _
  rw [eval_substitute, eval_substitute, eval_specializeMarker, eval_specializeMarker]
  have hx := congrArg (atPoint (splitPoint 0 x)) he
  rw [eval_substitute, eval_substitute] at hx
  change atPoint (endpoints _ _) _ = atPoint (endpoints _ _) _ at hx
  rw [endpoints_extend, endpoints_extend] at hx
  simp only [Int.cast_zero]
  exact hx

lemma boundedUnitBox {ι : Type*} (h : Poly ι) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) → |atPoint x h| ≤ M := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    refine ⟨|(c:ℝ)|+1, by positivity, fun x _ => ?_⟩
    rw [show atPoint x (MvPolynomial.C c) = (c:ℝ) from MvPolynomial.eval₂_C _ _ _]
    linarith
  | add h k ih ik =>
    obtain ⟨M, hM, hm⟩ := ih
    obtain ⟨N, hN, hn⟩ := ik
    refine ⟨M+N, add_pos hM hN, fun x hx => ?_⟩
    rw [map_add]
    exact (abs_add_le ..).trans (add_le_add (hm x hx) (hn x hx))
  | mul_X h i ih =>
    obtain ⟨M, hM, hm⟩ := ih
    refine ⟨M, hM, fun x hx => ?_⟩
    rw [map_mul, atPoint_X, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)).trans (by simpa using hm x hx)

lemma boundedCharts {ι κ : Type*} (C : List (Chart ι κ)) (h : Poly ι) :
    ∃ M : ℝ, 0 < M ∧ ∀ c ∈ C, ∀ x : κ → ℝ, (∀ i, |x i| ≤ 1) →
      |atPoint (endpoints c.left x) h| ≤ M := by
  induction C with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons c cs ih =>
    obtain ⟨M, hM, hm⟩ := ih
    obtain ⟨N, hN, hn⟩ := boundedUnitBox (substitute c.left h)
    refine ⟨max M N, hM.trans_le (le_max_left ..), fun d hd x hx => ?_⟩
    rcases List.mem_cons.mp hd with rfl|hd
    · exact (eval_substitute x d.left h ▸ hn x hx).trans (le_max_right ..)
    · exact (hm d hd x hx).trans (le_max_left ..)

noncomputable def dampPoly {ι : Type*} (m : ℕ) (h : Poly ι) : Poly (Option ι) :=
  let w := MvPolynomial.X none
  w * (1-w) + (1-w)^m * substitute (fun i => MvPolynomial.X (some i)) h

lemma eval_dampPoly {ι : Type*} (u : Option ι → ℝ) (m : ℕ) (h : Poly ι) :
    atPoint u (dampPoly m h) = u none * (1-u none) +
      (1-u none)^m * atPoint (fun i => u (some i)) h := by
  simp only [dampPoly, map_add, map_mul, map_pow, map_sub, map_one, atPoint_X, eval_substitute]

-- The extra coordinate damps values on the rays while preserving the value at the sample.
lemma certificateOfCompatible {ι κ : Type*} (C : List (Chart ι κ)) (test : ι → ℝ)
    (h k : Poly ι) (ht : 0 < atPoint test h ∧ atPoint test h < 1)
    (hc : Compatible {c | c ∈ C} h k) : CertOn (chartSet {c | c ∈ C} test) := by
  obtain ⟨M, hM, hm⟩ := boundedCharts C h
  obtain ⟨m, hsmall⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1/16 : ℝ) / M by positivity) (show (1/2 : ℝ) < 1 by norm_num)
  apply (certOn_rays_iff _ _ _).mpr
  refine ⟨dampPoly m h, dampPoly m k, ?_, ?_⟩
  · simpa [eval_dampPoly, splitPoint] using ht
  rintro _ ⟨c, hc', rfl⟩ u hu
  let x : κ → ℝ := fun i => u (some i)
  let w := u none
  have hw : w ∈ Set.Icc (1/2 : ℝ) (3/4) := hu none (Set.mem_univ _)
  have hx (i : κ) : |x i| ≤ 1 := abs_le.mpr (hu (some i) (Set.mem_univ _))
  have he := congrArg (atPoint x) (hc c hc')
  rw [eval_substitute, eval_substitute] at he
  change atPoint (endpoints c.left x) h = atPoint (endpoints c.right x) k at he
  simp only [liftChart, endpoints_extend, eval_dampPoly, splitPoint]
  change w * (1-w) + (1-w)^m * atPoint (endpoints c.left x) h =
    w * (1-w) + (1-w)^m * atPoint (endpoints c.right x) k ∧ _
  refine ⟨by rw [he], ?_⟩
  let z := atPoint (endpoints c.left x) h
  have hz : |z| ≤ M := hm c hc' x hx
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1-w by linarith [hw.2])
    (show 1-w ≤ 1/2 by linarith [hw.1]) m
  have heps : |(1-w)^m*z| < 1/16 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith [hw.2]) m)]
    exact (mul_le_mul hpow hz (abs_nonneg _) (by positivity)).trans_lt
      ((lt_div_iff₀ hM).mp hsmall)
  have hb : (1/2 : ℝ)*(1/4) ≤ w*(1-w) := mul_le_mul hw.1 (by linarith [hw.2]) (by norm_num)
    (by linarith [hw.1])
  change 0 < w*(1-w)+(1-w)^m*z ∧ w*(1-w)+(1-w)^m*z < 1
  obtain ⟨hl, hr⟩ := abs_lt.mp heps
  constructor <;> nlinarith [sq_nonneg (w-1/2)]


noncomputable def xTime {ι κ : Type*} : Poly (JoinVar ι κ) := MvPolynomial.X none
noncomputable def xLeft {ι κ : Type*} (i : ι) : Poly (JoinVar ι κ) := MvPolynomial.X (some (.inl i))
noncomputable def xRight {ι κ : Type*} (i : ι) : Poly (JoinVar ι κ) := MvPolynomial.X (some (.inr (.inl i)))
noncomputable def xParam {ι κ : Type*} (i : κ) : Poly (JoinVar ι κ) := MvPolynomial.X (some (.inr (.inr i)))
noncomputable def rayScale {ι κ : Type*} : Poly (JoinVar ι κ) := xTime * (1-xTime)

noncomputable def recoverParam {ι κ : Type*} (p : JoinVar ι κ → ℝ) (i : κ) : ℝ :=
  atPoint p (xParam i) / atPoint p rayScale

lemma eval_rayScale {ι κ : Type*} (p : JoinVar ι κ → ℝ) :
    atPoint p rayScale = p none * (1-p none) := by
  simp only [rayScale, xTime, map_mul, map_sub, map_one, atPoint_X]

lemma rayScale_ne {ι κ : Type*} (p : JoinVar ι κ → ℝ) (ht : 2 ≤ p none) :
    atPoint p rayScale ≠ 0 := by
  rw [eval_rayScale]
  exact mul_ne_zero (by linarith) (by linarith)

lemma recovered_scale {ι κ : Type*} (p : JoinVar ι κ → ℝ) (ht : 2 ≤ p none) (i : κ) :
    atPoint p (xParam i) = atPoint p rayScale * recoverParam p i := by
  unfold recoverParam
  field_simp [rayScale_ne p ht]

lemma recovering_join {ι κ : Type*} (a b : ι → ℝ) (u : κ → ℝ) (t : ℝ) (ht : 2 ≤ t) :
    recoverParam (joinPoint a b u t) = u := by
  funext i
  rw [recoverParam, eval_rayScale]
  change atPoint _ (MvPolynomial.X _) / _ = _
  rw [atPoint_X]
  change t*(1-t)*u i / (t*(1-t)) = u i
  field_simp [show t ≠ 0 by linarith, show 1-t ≠ 0 by linarith]

lemma clearChartCoordinate {ι κ : Type*} (H : Poly κ) (V S : Poly (JoinVar ι κ)) :
    ∃ G : Poly (JoinVar ι κ), ∀ p : JoinVar ι κ → ℝ, 2 ≤ p none →
      (atPoint p G = 0 ↔ atPoint p V = atPoint p S * atPoint (recoverParam p) H) := by
  obtain ⟨d, g, hg⟩ := homogenizeBlock H rayScale xParam
  refine ⟨V*rayScale^d-S*g, fun p ht => ?_⟩
  simp only [map_sub, map_mul, map_pow, hg p (recoverParam p) (recovered_scale p ht)]
  have hn := pow_ne_zero d (rayScale_ne p ht)
  constructor
  · intro he
    apply mul_right_cancel₀ hn
    linear_combination he
  · intro he
    rw [he]
    ring

lemma chartEquation {ι κ : Type*} [Fintype ι] (c : Chart ι κ) :
    ∃ G : Poly (JoinVar ι κ), ∀ p : JoinVar ι κ → ℝ, 2 ≤ p none →
      (atPoint p G = 0 ↔ p = joinPoint (endpoints c.left (recoverParam p))
        (endpoints c.right (recoverParam p)) (recoverParam p) (p none)) := by
  classical
  choose L hL using fun i => clearChartCoordinate (c.left i) (xLeft i) (1-xTime)
  choose R hR using fun i => clearChartCoordinate (c.right i) (xRight i) xTime
  refine ⟨∑ i, (L i ^ 2 + R i ^ 2), fun p ht => ?_⟩
  rw [map_sum]
  simp only [map_add, map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
  constructor
  · intro hs
    funext j
    rcases j with _|i
    · rfl
    rcases i with i|i
    · have h0 := hs i (Finset.mem_univ _)
      have h := (hL i p ht).mp (by nlinarith [sq_nonneg (atPoint p (R i))])
      simpa only [xLeft, xTime, map_sub, map_one, atPoint_X, joinPoint, endpoints] using h
    rcases i with i|i
    · have h0 := hs i (Finset.mem_univ _)
      have h := (hR i p ht).mp (by nlinarith [sq_nonneg (atPoint p (L i))])
      simpa only [xRight, xTime, atPoint_X, joinPoint, endpoints] using h
    · simpa only [xParam, atPoint_X, eval_rayScale, joinPoint] using recovered_scale p ht i
  · intro he i _
    have hl := congrFun he (some (.inl i))
    have hr := congrFun he (some (.inr (.inl i)))
    rw [(hL i p ht).mpr (by simpa only [xLeft, xTime, map_sub, map_one, atPoint_X, joinPoint, endpoints] using hl)]
    rw [(hR i p ht).mpr (by simpa only [xRight, xTime, atPoint_X, joinPoint, endpoints] using hr)]
    norm_num

lemma chartsEquation {ι κ : Type*} [Fintype ι] (C : List (Chart ι κ)) :
    ∃ G : Poly (JoinVar ι κ), ∀ p : JoinVar ι κ → ℝ, 2 ≤ p none →
      (atPoint p G = 0 ↔ ∃ c ∈ C, p = joinPoint (endpoints c.left (recoverParam p))
        (endpoints c.right (recoverParam p)) (recoverParam p) (p none)) := by
  induction C with
  | nil => exact ⟨1, by simp⟩
  | cons c cs ih =>
    obtain ⟨g, hg⟩ := chartEquation c
    obtain ⟨f, hf⟩ := ih
    refine ⟨g*f, fun p ht => ?_⟩
    rw [map_mul, mul_eq_zero, hg p ht, hf p ht]
    simp

def WeakBasic {ι : Type*} (S : Set (ι → ℝ)) : Prop :=
  ∃ L : List (Poly ι), ∀ p : ι → ℝ, p ∈ S ↔ ∀ g ∈ L, atPoint p g ≤ 0

lemma basic_inter {ι : Type*} {S T : Set (ι → ℝ)} (hs : WeakBasic S) (ht : WeakBasic T) :
    WeakBasic (S ∩ T) := by
  obtain ⟨L, hL⟩ := hs
  obtain ⟨M, hM⟩ := ht
  exact ⟨L++M, fun p => by simp [Set.mem_inter_iff, hL, hM]; aesop⟩

lemma basic_union_zero {ι : Type*} (f : Poly ι) {S : Set (ι → ℝ)} (h : WeakBasic S) :
    WeakBasic ({p | atPoint p f = 0} ∪ S) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.map (fun g => f^2*g), fun p => ?_⟩
  simp only [Set.mem_union, Set.mem_setOf_eq, hL, List.forall_mem_map, map_mul, map_pow]
  by_cases hp : atPoint p f = 0
  · simp [hp]
  · have hm (r : ℝ) : atPoint p f ^ 2 * r ≤ 0 ↔ r ≤ 0 := by
      simpa only [mul_zero] using (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hp) (b := r) (c := 0))
    simp [hp, hm]

lemma basic_weak {ι : Type*} (g : Poly ι) : WeakBasic {p | atPoint p g ≤ 0} :=
  ⟨[g], fun p => by simp⟩

lemma basic_all {ι α : Type*} [Fintype α] (S : α → Set (ι → ℝ)) (h : ∀ i, WeakBasic (S i)) :
    WeakBasic {p | ∀ i, p ∈ S i} := by
  classical
  choose L hL using h
  refine ⟨Finset.univ.toList.flatMap L, fun p => ?_⟩
  simp [hL]
  aesop

lemma basic_inputBox {ι κ : Type*} [Fintype κ] :
    ∃ L : List (Poly (JoinVar ι (Option κ))), ∀ p : JoinVar ι (Option κ) → ℝ, 2 ≤ p none →
      (recoverParam p ∈ Set.univ.pi rayIntervals ↔ ∀ g ∈ L, atPoint p g ≤ 0) := by
  classical
  let K : Poly (JoinVar ι (Option κ)) := rayScale
  let Z : Option κ → Poly (JoinVar ι (Option κ)) := xParam
  let lower : Option κ → Poly (JoinVar ι (Option κ)) := splitPoint ((2*Z none-K)*K*(-1))
    (fun i => -(Z (some i)+K)*K)
  let upper : Option κ → Poly (JoinVar ι (Option κ)) := splitPoint ((4*Z none-3*K)*K)
    (fun i => (Z (some i)-K)*K)
  refine ⟨Finset.univ.toList.flatMap (fun i => [lower i, upper i]), fun p ht => ?_⟩
  rw [Set.mem_univ_pi]
  simp only [List.forall_mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_implies,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  apply forall_congr'
  intro i
  have hn : atPoint p K ^ 2 > 0 := sq_pos_of_ne_zero (rayScale_ne p ht)
  have he (j : Option κ) : atPoint p (Z j) = atPoint p K * recoverParam p j := recovered_scale p ht j
  have hm (r : ℝ) : r * atPoint p K ^ 2 ≤ 0 ↔ r ≤ 0 := by
    simpa only [zero_mul] using (mul_le_mul_iff_left₀ hn (b := r) (c := 0))
  cases i with
  | none =>
    change (_ ≤ _ ∧ _ ≤ _) ↔ _
    simp only [lower, upper, splitPoint, map_mul, map_sub, map_neg, map_one, map_ofNat, he]
    let k := atPoint p K
    let x := recoverParam p none
    change (1/2 ≤ x ∧ x ≤ 3/4) ↔ (2*(k*x)-k)*k*(-1) ≤ 0 ∧ (4*(k*x)-3*k)*k ≤ 0
    rw [show (2*(k*x)-k)*k*(-1) = (1-2*x)*k^2 by ring,
      show (4*(k*x)-3*k)*k = (4*x-3)*k^2 by ring,
      hm, hm]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  | some i =>
    change (_ ≤ _ ∧ _ ≤ _) ↔ _
    simp only [lower, upper, splitPoint, map_mul, map_add, map_sub, map_neg, he]
    let k := atPoint p K
    let x := recoverParam p (some i)
    change (-1 ≤ x ∧ x ≤ 1) ↔ -(k*x+k)*k ≤ 0 ∧ (k*x-k)*k ≤ 0
    rw [show -(k*x+k)*k = (-x-1)*k^2 by ring,
      show (k*x-k)*k = (x-1)*k^2 by ring,
      hm, hm]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma halfGridEquation {ι : Type*} [Fintype ι] (test : ι → ℝ)
    (ht : ∀ i, ∃ z : ℤ, 2 * test i = (z : ℝ)) :
    ∃ G : Poly ι, ∀ p : ι → ℝ, atPoint p G = 0 ↔ p = test := by
  classical
  choose z hz using ht
  refine ⟨∑ i, (2*MvPolynomial.X i-MvPolynomial.C (z i))^2, fun p => ?_⟩
  rw [map_sum]
  simp only [map_pow, map_sub, map_mul, map_ofNat, atPoint_X]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  have he (i : ι) : atPoint p (MvPolynomial.C (z i)) = (z i : ℝ) := MvPolynomial.eval₂_C _ _ _
  simp only [he, ← hz, Finset.mem_univ, true_implies]
  constructor
  · intro h
    funext i
    nlinarith [h i]
  · rintro rfl i
    ring

lemma basic_labeledRays {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : List (Chart ι (Option κ))) (test : ι → ℝ) (ht : ∀ i, ∃ z : ℤ, 2*test i = (z:ℝ)) :
    WeakBasic (labeledRays {c | c ∈ C} (Set.univ.pi rayIntervals) test) := by
  classical
  let pt : JoinVar ι (Option κ) → ℝ := joinPoint test test (fun _ => 0) 0
  have hp (j) : ∃ z : ℤ, 2 * pt j = (z:ℝ) := by
    rcases j with _|i
    · exact ⟨0, by simp [pt, joinPoint]⟩
    rcases i with i|i
    · simpa [pt, joinPoint] using ht i
    rcases i with i|i <;> exact ⟨0, by simp [pt, joinPoint]⟩
  obtain ⟨T, hT⟩ := halfGridEquation pt hp
  obtain ⟨G, hG⟩ := chartsEquation C
  obtain ⟨L, hL⟩ := basic_inputBox (ι := ι) (κ := κ)
  let V : Set (JoinVar ι (Option κ) → ℝ) :=
    {p | ∀ g ∈ (2-xTime) :: G^2 :: L, atPoint p g ≤ 0}
  have hh : WeakBasic V := ⟨_, fun _ => Iff.rfl⟩
  have heq : labeledRays {c | c ∈ C} (Set.univ.pi rayIntervals) test =
      {p | atPoint p T = 0} ∪ V := by
    ext p
    have hg : atPoint p (G^2) ≤ 0 ↔ atPoint p G = 0 := by
      rw [map_pow]
      constructor
      · intro h
        nlinarith [sq_nonneg (atPoint p G)]
      · rintro h
        simp [h]
    have hv : p ∈ V ↔ 2 ≤ p none ∧ atPoint p G = 0 ∧ ∀ g ∈ L, atPoint p g ≤ 0 := by
      simp only [V, Set.mem_setOf_eq, List.forall_mem_cons, hg, map_sub, map_ofNat, xTime, atPoint_X, sub_nonpos]
    rw [Set.mem_union, Set.mem_setOf_eq, hT, hv]
    change (p = pt ∨ _) ↔ _
    apply or_congr_right
    constructor
    · rintro ⟨c, hc, u, hu, t, ht, rfl⟩
      let a := endpoints c.left u
      let b := endpoints c.right u
      have hre := recovering_join a b u t ht
      refine ⟨ht, (hG _ ht).mpr ⟨c, hc, ?_⟩, (hL _ ht).mp (hre.symm ▸ hu)⟩
      rw [show recoverParam (joinPoint (endpoints c.left u) (endpoints c.right u) u t) = u from hre]
      rfl
    · rintro ⟨hpt, hg, hbox⟩
      obtain ⟨c, hc, heq⟩ := (hG _ hpt).mp hg
      exact ⟨c, hc, recoverParam p, (hL _ hpt).mpr hbox, p none, hpt, heq⟩
  rw [heq]
  exact basic_union_zero T hh

lemma basic_chartSet {ι κ : Type*} [Fintype ι] [Fintype κ] (C : List (Chart ι κ))
    (test : ι → ℝ) (ht : ∀ i, ∃ z : ℤ, 2*test i = (z:ℝ)) :
    WeakBasic (chartSet {c | c ∈ C} test) := by
  have hC : liftChart '' {c | c ∈ C} = {c | c ∈ C.map liftChart} := by
    ext c
    simp [Set.mem_image]
  unfold chartSet
  rw [hC]
  apply basic_labeledRays
  intro i
  cases i with
  | none => exact ⟨0, by simp [splitPoint]⟩
  | some i => exact ht i


lemma weakBasic_system {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    (hb : WeakBasic S) (e : ι ≃ Fin (Fintype.card ι)) :
    ∃ qs : List (S_mo_21120.Inequality (Fintype.card ι)),
      ∀ p : Fin (Fintype.card ι) → ℝ, p ∈ S_mo_21120.solutionSet qs ↔ (p ∘ e) ∈ S := by
  obtain ⟨L, hL⟩ := hb
  choose terms ht using fun g : Poly ι => polynomial_as_terms (substitute (fun i => MvPolynomial.X (e i)) g)
  refine ⟨L.map (fun g => (false, terms g)), fun p => ?_⟩
  rw [hL]
  unfold S_mo_21120.solutionSet
  simp only [Set.mem_ofPred_eq]
  simp only [List.forall_mem_map, Bool.false_eq_true, if_false]
  apply forall_congr'
  intro g
  rw [ht]
  change (_ → atPoint p (substitute _ g) ≤ 0) ↔ _
  rw [eval_substitute]
  simp only [atPoint_X]
  rfl

lemma cert_transport {ι : Type*} [Fintype ι] (S : Set (ι → ℝ))
    (e : ι ≃ Fin (Fintype.card ι)) (qs : List (S_mo_21120.Inequality (Fintype.card ι)))
    (hs : ∀ p : Fin (Fintype.card ι) → ℝ, p ∈ S_mo_21120.solutionSet qs ↔ (p ∘ e) ∈ S) :
    HasCertificate ⟨_, qs⟩ ↔ CertOn S := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨substitute (fun i => MvPolynomial.X (e.symm i)) h, fun p hp => ?_⟩
    rw [eval_substitute]
    simp only [atPoint_X]
    apply hh (p ∘ e.symm)
    apply (hs _).mpr
    simpa [Function.comp_def] using hp
  · rintro ⟨h, hh⟩
    refine ⟨substitute (fun i => MvPolynomial.X (e i)) h, fun p hp => ?_⟩
    change 0 < atPoint p _ ∧ atPoint p _ < 1
    rw [eval_substitute]
    simp only [atPoint_X]
    exact hh _ ((hs p).mp hp)


lemma substitute_X {ι κ : Type*} (f : ι → Poly κ) (i : ι) :
    substitute f (MvPolynomial.X i) = f i := MvPolynomial.eval₂_X _ _ _

lemma substitute_C {ι κ : Type*} (f : ι → Poly κ) (c : ℤ) :
    substitute f (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.eval₂_C _ _ _

lemma substitute_substitute {ι κ ν : Type*} (f : ι → Poly κ) (g : κ → Poly ν) (h : Poly ι) :
    substitute g (substitute f h) = substitute (fun i => substitute g (f i)) h := by
  induction h using MvPolynomial.induction_on with
  | C c => simp only [substitute_C]
  | add h k ih ik => simp only [map_add, ih, ik]
  | mul_X h i ih => simp only [map_mul, substitute_X, ih]

lemma substitute_chain {ι κ : Type*} [Fintype ι] (f : ι → Poly κ) (h : Poly ι) (j : κ) :
    MvPolynomial.pderiv j (substitute f h) =
      ∑ i, substitute f (MvPolynomial.pderiv i h) * MvPolynomial.pderiv j (f i) := by
  classical
  induction h using MvPolynomial.induction_on with
  | C c => simp [substitute_C]
  | add h k ih ik => simp only [map_add, ih, ik, add_mul, Finset.sum_add_distrib]
  | mul_X h i ih =>
    simp only [map_mul, substitute_X, MvPolynomial.pderiv_mul, map_add, ih,
      add_mul, Finset.sum_add_distrib, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · simp [mul_ite, apply_ite, ite_mul]

abbrev Marked (ι τ : Type*) := ι ⊕ τ
abbrev Param (κ : Type*) := Option (Option κ)

noncomputable def liftParam {κ : Type*} : Poly κ →+* Poly (Param κ) :=
  substitute (fun i => MvPolynomial.X (some (some i)))

noncomputable def tangentMap {ι κ τ : Type*} [DecidableEq τ] (o : τ)
    (f : ι → Poly κ) (v : τ → Poly κ) : Marked ι τ → Poly (Param κ)
  | Sum.inl i => liftParam (f i)
  | Sum.inr j => (if j = o then MvPolynomial.X (some none) else 0) +
      MvPolynomial.X none * liftParam (v j)

noncomputable def baseMap {ι τ : Type*} [DecidableEq τ] (o : τ) (y : ℤ) :
    Marked ι τ → Poly ι
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr j => if j = o then MvPolynomial.C y else 0

noncomputable def atTangentZero {κ : Type*} (y : ℤ) : Param κ → Poly κ
  | none => 0
  | some none => MvPolynomial.C y
  | some (some i) => MvPolynomial.X i

lemma substitute_vars {ι : Type*} (h : Poly ι) : substitute MvPolynomial.X h = h := by
  induction h using MvPolynomial.induction_on with
  | C c => exact substitute_C _ _
  | add h k ih ik => rw [map_add, ih, ik]
  | mul_X h i ih => rw [map_mul, substitute_X, ih]

lemma tangentZero_lift {κ : Type*} (y : ℤ) (h : Poly κ) :
    substitute (atTangentZero y) (liftParam h) = h := by
  unfold liftParam
  rw [substitute_substitute]
  simpa only [substitute_X, atTangentZero] using substitute_vars h

lemma tangentZero_substitute {ι κ τ : Type*} [DecidableEq τ] (o : τ) (y : ℤ)
    (f : ι → Poly κ) (v : τ → Poly κ) (h : Poly (Marked ι τ)) :
    substitute (atTangentZero y) (substitute (tangentMap o f v) h) =
      substitute f (substitute (baseMap o y) h) := by
  rw [substitute_substitute, substitute_substitute]
  congr 2
  funext i
  rcases i with i|i
  · simp [tangentMap, baseMap, tangentZero_lift, substitute_X]
  · by_cases hi : i = o <;>
      simp [tangentMap, baseMap, hi, substitute_X, substitute_C, atTangentZero]

lemma tangent_lift_deriv {κ : Type*} (h : Poly κ) :
    MvPolynomial.pderiv none (liftParam h) = 0 := by
  classical
  induction h using MvPolynomial.induction_on with
  | C c => simp [liftParam, substitute_C]
  | add h k ih ik => simp only [map_add, ih, ik, add_zero]
  | mul_X h i ih =>
    rw [map_mul, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add]
    simp [liftParam, substitute_X, MvPolynomial.pderiv_X, Pi.single_apply]

noncomputable def markerGradient {ι τ : Type*} [DecidableEq τ] (o : τ) (y : ℤ)
    (h : Poly (Marked ι τ)) (j : τ) : Poly ι :=
  substitute (baseMap o y) (MvPolynomial.pderiv (.inr j) h)

-- Differentiating in the common tangent parameter extracts a linear equation on marker derivatives.
lemma tangent_identity {ι κ τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (o : τ) (y : ℤ) (f : ι → Poly κ) (v : τ → Poly κ) (h : Poly (Marked ι τ)) :
    substitute (atTangentZero y) (MvPolynomial.pderiv none (substitute (tangentMap o f v) h)) =
      ∑ j, substitute f (markerGradient o y h j) * v j := by
  classical
  rw [substitute_chain, map_sum, Fintype.sum_sum_type]
  have hleft (i : ι) : MvPolynomial.pderiv none (tangentMap o f v (.inl i)) = 0 :=
    tangent_lift_deriv _
  simp only [hleft, mul_zero, map_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, tangentZero_substitute]
  congr 1
  have hd : MvPolynomial.pderiv (none : Param κ) (tangentMap o f v (.inr j)) = liftParam (v j) := by
    by_cases hj : j = o <;>
      simp [tangentMap, hj, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        Pi.single_apply, tangent_lift_deriv]
  rw [hd, tangentZero_lift]


structure LinearSide (ι τ : Type*) where
  args : ι → Poly ι
  weights : τ → Poly ι

noncomputable def response {ι τ : Type*} [Fintype τ] (s : LinearSide ι τ) (F : τ → Poly ι) :
    Poly ι := ∑ j, substitute s.args (F j) * s.weights j

noncomputable def tangentChart {ι τ : Type*} [DecidableEq τ] (o : τ)
    (r : LinearSide ι τ × LinearSide ι τ) : Chart (Marked ι τ) (Param ι) :=
  ⟨tangentMap o r.1.args r.1.weights, tangentMap o r.2.args r.2.weights⟩

noncomputable def identifyChart {ι τ : Type*} [DecidableEq τ] (o i : τ) :
    Chart (Marked ι τ) (Param ι) :=
  tangentChart o (⟨MvPolynomial.X, Pi.single i 1⟩, ⟨MvPolynomial.X, Pi.single i 1⟩)

noncomputable def normalizeChart {ι τ : Type*} [DecidableEq τ] (o : τ) :
    Chart (Marked ι τ) (Param ι) :=
  tangentChart o (⟨MvPolynomial.X, Pi.single o 1⟩, ⟨fun _ => 0, Pi.single o 1⟩)

noncomputable def linearCharts {ι τ : Type*} [Fintype τ] [DecidableEq τ] (o : τ)
    (rels : List (LinearSide ι τ × LinearSide ι τ)) : List (Chart (Marked ι τ) (Param ι)) :=
  normalizeChart o :: (Finset.univ.toList.map (identifyChart o) ++ rels.map (tangentChart o))

noncomputable def axisHom {ι τ : Type*} [DecidableEq τ] (o : τ) : Poly (Marked ι τ) →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (Sum.elim (fun _ => 0) (fun j => if j = o then Polynomial.X else 0))

noncomputable def sample {ι τ : Type*} [DecidableEq τ] (o : τ) : Marked ι τ → ℝ :=
  Sum.elim (fun _ => 0) (fun j => if j = o then 1/2 else 0)

lemma axisHom_X {ι τ : Type*} [DecidableEq τ] (o : τ) (i : Marked ι τ) :
    axisHom o (MvPolynomial.X i) = Sum.elim (fun _ => 0) (fun j => if j = o then Polynomial.X else 0) i :=
  MvPolynomial.eval₂_X _ _ _

lemma axisHom_C {ι τ : Type*} [DecidableEq τ] (o : τ) (z : ℤ) :
    axisHom (ι := ι) o (MvPolynomial.C z) = Polynomial.C z := MvPolynomial.eval₂_C _ _ _

lemma eval_axis_sample {ι τ : Type*} [DecidableEq τ] (o : τ) (h : Poly (Marked ι τ)) :
    (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (1/2)) (axisHom o h) = atPoint (sample o) h := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [axisHom_C, atPoint]
  | add h k ih ik => simp only [map_add, ih, ik]
  | mul_X h i ih =>
    rw [map_mul, map_mul, map_mul, ih, atPoint_X, axisHom_X]
    congr 1
    rcases i with i|i
    · simp [sample]
    · by_cases hi : i = o <;> simp [sample, hi]

lemma axis_derivative {ι τ : Type*} [DecidableEq τ] (o : τ) (h : Poly (Marked ι τ)) :
    axisHom o (MvPolynomial.pderiv (.inr o) h) = (axisHom o h).derivative := by
  classical
  induction h using MvPolynomial.induction_on with
  | C c => simp [axisHom_C]
  | add h k ih ik => simp only [map_add, Polynomial.derivative_add, ih, ik]
  | mul_X h i ih =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, ih, axisHom_X, MvPolynomial.pderiv_X]
    rcases i with i|i
    · simp [Pi.single_apply]
    · by_cases hi : i = o <;> simp [hi, Pi.single_apply, Ne.symm, mul_comm, add_comm]

lemma zeroBase_axis {ι τ : Type*} [DecidableEq τ] (o : τ) (y : ℤ) (h : Poly (Marked ι τ)) :
    substitute (fun _ : ι => (0 : Poly ι)) (substitute (baseMap o y) h) =
      MvPolynomial.C ((axisHom o h).eval y) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [substitute_C, axisHom_C]
  | add h k ih ik => simp only [map_add, Polynomial.eval_add, ih, ik]
  | mul_X h i ih =>
    simp only [map_mul, substitute_X, axisHom_X, Polynomial.eval_mul, ih]
    congr 1
    rcases i with i|i
    · simp [baseMap, substitute_X]
    · by_cases hi : i = o <;> simp [baseMap, hi, substitute_C]

lemma nonzeroAxisGradient {ι τ : Type*} [DecidableEq τ] (o : τ) (h : Poly (Marked ι τ))
    (ht : 0 < atPoint (sample o) h ∧ atPoint (sample o) h < 1) :
    ∃ (y c : ℤ), c ≠ 0 ∧ substitute (fun _ : ι => (0 : Poly ι)) (markerGradient o y h o) =
      MvPolynomial.C c := by
  let P := axisHom o h
  have hn : P.derivative ≠ 0 := by
    intro hz
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp hz)
    have hcast : atPoint (sample o) h = (c:ℝ) := by
      rw [← eval_axis_sample]
      change (Polynomial.eval₂RingHom _ _) P = _
      rw [← hc]
      simp
    rw [hcast] at ht
    have h₁ : 0 < c := by exact_mod_cast ht.1
    have h₂ : c < 1 := by exact_mod_cast ht.2
    omega
  obtain ⟨y, hy⟩ : ∃ y : ℤ, P.derivative.eval y ≠ 0 := by
    by_contra! h
    apply hn
    apply Polynomial.funext
    simpa using h
  refine ⟨y, P.derivative.eval y, hy, ?_⟩
  rw [markerGradient, zeroBase_axis, axis_derivative]

lemma linearNecessary {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (o : τ) (rels : List (LinearSide ι τ × LinearSide ι τ))
    (hc : CertOn (chartSet {c | c ∈ linearCharts (ι := ι) o rels} (sample o))) :
    ∃ (F : τ → Poly ι) (d : ℤ), d ≠ 0 ∧ F o = MvPolynomial.C d ∧
      ∀ r ∈ rels, response r.1 F = response r.2 F := by
  classical
  obtain ⟨h, k, ht, hcompat⟩ := compatibleOfCertificate _ _ hc
  obtain ⟨y, d, hd, he⟩ := nonzeroAxisGradient o h ht
  let F := markerGradient o y h
  let G := markerGradient o y k
  have heq (r : LinearSide ι τ × LinearSide ι τ) (hr : tangentChart o r ∈ linearCharts o rels) :
      response r.1 F = response r.2 G := by
    have hh := congrArg (fun q => substitute (atTangentZero y) (MvPolynomial.pderiv none q))
      (hcompat (tangentChart o r) hr)
    simpa only [tangentChart, tangent_identity, response, F, G] using hh
  have hfg : F = G := by
    funext j
    have hmem : identifyChart (ι := ι) o j ∈ linearCharts o rels := by simp [linearCharts]
    have hrel := heq _ hmem
    simpa [response, substitute_vars, Pi.single_apply, mul_ite] using hrel
  have hmem : normalizeChart (ι := ι) o ∈ linearCharts o rels := by simp [linearCharts]
  have hnorm := heq _ hmem
  rw [← hfg] at hnorm
  refine ⟨F, d, hd, ?_, fun r hr => ?_⟩
  · have hn : F o = substitute (fun _ => 0) (F o) := by
      simpa [response, substitute_vars, Pi.single_apply, mul_ite] using hnorm
    exact hn.trans he
  · have hm : tangentChart o r ∈ linearCharts o rels := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    exact (heq r hm).trans (hfg ▸ rfl)

noncomputable def linearPolynomial {ι τ : Type*} [Fintype τ] (F : τ → Poly ι) : Poly (Marked ι τ) :=
  ∑ j, MvPolynomial.X (.inr j) * substitute (fun i => MvPolynomial.X (.inl i)) (F j)

lemma tangent_embed {ι τ : Type*} [DecidableEq τ] (o : τ) (s : LinearSide ι τ) (h : Poly ι) :
    substitute (tangentMap o s.args s.weights) (substitute (fun i => MvPolynomial.X (.inl i)) h) =
      liftParam (substitute s.args h) := by
  unfold liftParam
  rw [substitute_substitute, substitute_substitute]
  simp only [substitute_X, tangentMap, liftParam]

set_option maxHeartbeats 600000 in
lemma tangent_linearPolynomial {ι τ : Type*} [Fintype τ] [DecidableEq τ]
    (o : τ) (s : LinearSide ι τ) (F : τ → Poly ι) (hF : F o = 1) :
    substitute (tangentMap o s.args s.weights) (linearPolynomial F) =
      MvPolynomial.X (some none) + MvPolynomial.X none * liftParam (response s F) := by
  classical
  simp only [linearPolynomial, map_sum, map_mul, substitute_X, tangent_embed o s, tangentMap,
    add_mul, Finset.sum_add_distrib, response, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · simp [ite_mul, hF]
  · apply Finset.sum_congr rfl
    intro i _
    ring

lemma linearSufficient {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (o : τ) (rels : List (LinearSide ι τ × LinearSide ι τ))
    (F : τ → Poly ι) (hF : F o = 1) (hr : ∀ r ∈ rels, response r.1 F = response r.2 F) :
    CertOn (chartSet {c | c ∈ linearCharts (ι := ι) o rels} (sample o)) := by
  classical
  apply certificateOfCompatible _ _ (linearPolynomial F) (linearPolynomial F)
  · have hs : atPoint (sample o) (linearPolynomial F) = 1/2 := by
      simp only [linearPolynomial, map_sum, map_mul, atPoint_X]
      simp [sample, ite_mul, hF]
    rw [hs]
    norm_num
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · change substitute (tangentMap o _ _) _ = substitute (tangentMap o _ _) _
      rw [tangent_linearPolynomial o (⟨MvPolynomial.X, Pi.single o 1⟩ : LinearSide ι τ) F hF,
        tangent_linearPolynomial o (⟨fun _ => 0, Pi.single o 1⟩ : LinearSide ι τ) F hF]
      simp [response, Pi.single_apply, mul_ite, hF]
    · rcases List.mem_append.mp hc with hI|hR
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hI
        rfl
      · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hR
        change substitute (tangentMap o r.1.args r.1.weights) _ =
          substitute (tangentMap o r.2.args r.2.weights) _
        rw [tangent_linearPolynomial o r.1 F hF, tangent_linearPolynomial o r.2 F hF, hr r hr']


def EdgeRelation {V E : Type*} (src dst : E → V) (x y : V) : Prop :=
  ∃ e, src e = x ∧ dst e = y


abbrev Exponents (ι : Type*) := ι →₀ ℕ

noncomputable def mono {ι : Type*} (u : Exponents ι) : Poly ι := MvPolynomial.monomial u 1

structure AffineAction (ι : Type*) where
  offset : Exponents ι
  linear : Exponents ι →+ Exponents ι

noncomputable def move {ι : Type*} (a : AffineAction ι) (u : Exponents ι) :=
  a.linear u + a.offset

noncomputable def exponentHom {ι : Type*} (a : AffineAction ι) : Poly ι →+* Poly ι :=
  AddMonoidAlgebra.mapDomainRingHom ℤ a.linear

noncomputable def affineArgs {ι : Type*} (a : AffineAction ι) (i : ι) : Poly ι :=
  exponentHom a (MvPolynomial.X i)

lemma substitute_affineArgs {ι : Type*} (a : AffineAction ι) (h : Poly ι) :
    substitute (affineArgs a) h = exponentHom a h := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    rw [substitute_C]
    change AddMonoidAlgebra.single 0 c = AddMonoidAlgebra.mapDomain a.linear (AddMonoidAlgebra.single 0 c)
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  | add h k ih ik => simp only [map_add, ih, ik]
  | mul_X h i ih => rw [map_mul, map_mul, ih, substitute_X]; rfl

noncomputable def pushPoly {ι : Type*} (a : AffineAction ι) (h : Poly ι) : Poly ι :=
  substitute (affineArgs a) h * mono a.offset

lemma push_monomial {ι : Type*} (a : AffineAction ι) (u : Exponents ι) (z : ℤ) :
    pushPoly a (MvPolynomial.monomial u z) = MvPolynomial.monomial (move a u) z := by
  rw [pushPoly, substitute_affineArgs]
  change AddMonoidAlgebra.mapDomain a.linear (AddMonoidAlgebra.single u z) *
    AddMonoidAlgebra.single a.offset 1 = AddMonoidAlgebra.single _ z
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
  rfl

lemma push_add {ι : Type*} (a : AffineAction ι) (h k : Poly ι) :
    pushPoly a (h+k) = pushPoly a h + pushPoly a k := by simp [pushPoly, add_mul]

def Adjacent {ι ε : Type*} (L R : ε → AffineAction ι) : Exponents ι → Exponents ι → Prop :=
  EdgeRelation (fun x : ε × Exponents ι => move (L x.1) x.2)
    (fun x => move (R x.1) x.2)

noncomputable def divergence {ι ε : Type*} [Fintype ε] (L R : ε → AffineAction ι)
    (F : ε → Poly ι) : Poly ι := ∑ e, (pushPoly (L e) (F e) - pushPoly (R e) (F e))

lemma pathDivergence {ι ε : Type*} [Fintype ε] (L R : ε → AffineAction ι) {v w : Exponents ι}
    (h : Relation.EqvGen (Adjacent L R) v w) :
    ∃ F : ε → Poly ι, divergence L R F = mono v - mono w := by
  classical
  induction h with
  | rel v w h =>
    obtain ⟨⟨e,u⟩, rfl,rfl⟩ := h
    refine ⟨Pi.single e (mono u), ?_⟩
    rw [divergence, Finset.sum_eq_single e]
    · rw [Pi.single_eq_same]
      exact congrArg₂ (·-·) (push_monomial (L e) u 1) (push_monomial (R e) u 1)
    · intro j _ hj
      simp [Pi.single_apply, hj, pushPoly]
    · simp
  | refl v => exact ⟨0, by simp [divergence, pushPoly]⟩
  | symm v w _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨-F, ?_⟩
    have hh : divergence L R (-F) = -divergence L R F := by
      simp only [divergence, Pi.neg_apply, pushPoly, map_neg, neg_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hh, hF]
    ring
  | trans v w z _ _ ih ik =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨G, hG⟩ := ik
    refine ⟨F+G, ?_⟩
    have hh : divergence L R (F+G) = divergence L R F + divergence L R G := by
      simp only [divergence, Pi.add_apply, push_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hh, hF, hG]
    ring

noncomputable def weigh {ι : Type*} (c : Exponents ι → ℤ) (p : Poly ι) : ℤ :=
  (AddMonoidAlgebra.coeff p).sum (fun u z => c u * z)

lemma weigh_monomial {ι : Type*} (c : Exponents ι → ℤ) (u : Exponents ι) (z : ℤ) :
    weigh c (MvPolynomial.monomial u z) = c u * z := by
  classical
  change (Finsupp.single u z).sum (fun u z => c u * z) = _
  exact Finsupp.sum_single_index (mul_zero _)

lemma weigh_add {ι : Type*} (c : Exponents ι → ℤ) (h k : Poly ι) :
    weigh c (h+k) = weigh c h + weigh c k := by
  classical
  apply Finsupp.sum_add_index
  · simp
  · intros
    ring

noncomputable def weighHom {ι : Type*} (c : Exponents ι → ℤ) : Poly ι →+ ℤ where
  toFun := weigh c
  map_zero' := by change (0 : Exponents ι →₀ ℤ).sum _ = 0; simp
  map_add' := weigh_add c

-- Summing coefficients over one connected component annihilates the divergence of every edge flow.
lemma connectedOfDivergence {ι ε : Type*} [Fintype ε] (L R : ε → AffineAction ι)
    (F : ε → Poly ι) (v w : Exponents ι) (d : ℤ) (hd : d ≠ 0)
    (hf : divergence L R F = (mono v - mono w) * MvPolynomial.C d) :
    Relation.EqvGen (Adjacent L R) v w := by
  classical
  let rel := Relation.EqvGen (Adjacent L R)
  let c : Exponents ι → ℤ := fun x => if rel v x then 1 else 0
  have he (e : ε) (u : Exponents ι) : c (move (L e) u) = c (move (R e) u) := by
    have hr : rel (move (L e) u) (move (R e) u) := .rel _ _ ⟨(e,u),rfl,rfl⟩
    have hh : rel v (move (L e) u) ↔ rel v (move (R e) u) :=
      ⟨fun h => .trans _ _ _ h hr, fun h => .trans _ _ _ h (.symm _ _ hr)⟩
    simp [c, hh]
  have hpush (e : ε) (p : Poly ι) : weighHom c (pushPoly (L e) p) = weighHom c (pushPoly (R e) p) := by
    induction p using MvPolynomial.induction_on' with
    | monomial u z => simp only [push_monomial, weighHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, weigh_monomial, he]
    | add h k ih ik => rw [push_add, push_add, map_add, map_add, ih, ik]
  have hh := congrArg (weighHom c) hf
  simp only [divergence, map_sum, map_sub, hpush, sub_self, Finset.sum_const_zero] at hh
  have hmul (u : Exponents ι) : mono u * MvPolynomial.C d = MvPolynomial.monomial u d := by
    change AddMonoidAlgebra.single u (1:ℤ) * AddMonoidAlgebra.single 0 d = _
    rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    rfl
  rw [sub_mul, map_sub, hmul, hmul] at hh
  change 0 = weigh c (MvPolynomial.monomial v d) - weigh c (MvPolynomial.monomial w d) at hh
  rw [weigh_monomial, weigh_monomial] at hh
  by_contra hn
  simp [c, show rel v v from .refl _, show ¬rel v w from hn] at hh
  exact hd hh.symm


abbrev Channels (ε : Type*) := Option (ε × Fin 3)

noncomputable def oneSide {ι τ : Type*} [DecidableEq τ] (args : ι → Poly ι)
    (j : τ) (m : Poly ι) : LinearSide ι τ := ⟨args, Pi.single j m⟩

lemma oneResponse {ι τ : Type*} [Fintype τ] [DecidableEq τ] (args : ι → Poly ι)
    (j : τ) (m : Poly ι) (F : τ → Poly ι) :
    response (oneSide args j m) F = substitute args (F j) * m := by
  classical
  simp [response, oneSide, Pi.single_apply, mul_ite]

noncomputable def edgeSide {ι ε : Type*} [DecidableEq ε] (a : AffineAction ι) (e : ε) (k : Fin 3) :
    LinearSide ι (Channels ε) × LinearSide ι (Channels ε) :=
  (oneSide MvPolynomial.X (some (e,k)) 1, oneSide (affineArgs a) (some (e,0)) (mono a.offset))

noncomputable def collectSide {ι ε : Type*} [Fintype ε] [DecidableEq ε] : LinearSide ι (Channels ε) :=
  ⟨MvPolynomial.X, ∑ e : ε, (Pi.single (some (e,1)) 1 - Pi.single (some (e,2)) 1)⟩

lemma collectResponse {ι ε : Type*} [Fintype ε] [DecidableEq ε] (F : Channels ε → Poly ι) :
    response collectSide F = ∑ e, (F (some (e,1)) - F (some (e,2))) := by
  classical
  simp only [response, collectSide, substitute_vars, Finset.sum_apply, Pi.sub_apply, Finset.mul_sum,
    mul_sub, Finset.sum_sub_distrib]
  have hh (k : Fin 3) : (∑ i, ∑ e : ε, F i * (Pi.single (M := fun _ : Channels ε => Poly ι) (some (e,k)) 1 i)) = ∑ e : ε, F (some (e,k)) := by
    rw [Finset.sum_comm]
    simp [Pi.single_apply, mul_ite]
  rw [hh 1, hh 2]

noncomputable def balanceRelations {ι ε : Type*} [Fintype ε] [DecidableEq ε]
    (L R : ε → AffineAction ι) (v w : Exponents ι) :
    List (LinearSide ι (Channels ε) × LinearSide ι (Channels ε)) :=
  (collectSide, oneSide MvPolynomial.X none (mono v - mono w)) ::
    Finset.univ.toList.flatMap (fun e => [edgeSide (L e) e 1, edgeSide (R e) e 2])

lemma edgeSide_iff {ι ε : Type*} [Fintype ε] [DecidableEq ε] (a : AffineAction ι) (e : ε) (k : Fin 3)
    (F : Channels ε → Poly ι) :
    response (edgeSide a e k).1 F = response (edgeSide a e k).2 F ↔
      F (some (e,k)) = pushPoly a (F (some (e,0))) := by
  simp only [edgeSide, oneResponse, substitute_vars, mul_one, pushPoly]

lemma balance_iff {ι ε : Type*} [Fintype ε] [DecidableEq ε] (L R : ε → AffineAction ι)
    (v w : Exponents ι) (F : Channels ε → Poly ι) :
    (∀ r ∈ balanceRelations L R v w, response r.1 F = response r.2 F) ↔
      (∑ e, (F (some (e,1)) - F (some (e,2)))) = (mono v - mono w) * F none ∧
      ∀ e, (F (some (e,1)) = pushPoly (L e) (F (some (e,0)))) ∧
        F (some (e,2)) = pushPoly (R e) (F (some (e,0))) := by
  simp only [balanceRelations, List.forall_mem_cons, List.forall_mem_flatMap, List.not_mem_nil,
    false_implies, implies_true, and_true, Finset.mem_toList, Finset.mem_univ, true_implies,
    edgeSide_iff, oneResponse, collectResponse, substitute_vars]
  rw [mul_comm (F none)]

noncomputable def computationSet {ι ε : Type*} [Fintype ι] [Fintype ε] [DecidableEq ε]
    (L R : ε → AffineAction ι) (v w : Exponents ι) :=
  chartSet {c | c ∈ linearCharts (none : Channels ε) (balanceRelations L R v w)}
    (sample (ι := ι) none)

lemma certificate_iff_connected {ι ε : Type*} [Fintype ι] [Fintype ε] [DecidableEq ε]
    (L R : ε → AffineAction ι) (v w : Exponents ι) :
    CertOn (computationSet L R v w) ↔ Relation.EqvGen (Adjacent L R) v w := by
  classical
  constructor
  · intro hc
    obtain ⟨F, d, hd, hn, hF⟩ := linearNecessary none _ hc
    obtain ⟨hb, he⟩ := (balance_iff L R v w F).mp hF
    apply connectedOfDivergence L R (fun e => F (some (e,0))) v w d hd
    rw [← hn, ← hb]
    apply Finset.sum_congr rfl
    intro e _
    rw [(he e).1, (he e).2]
  · intro hc
    obtain ⟨g, hg⟩ := pathDivergence L R hc
    let F : Channels ε → Poly ι
      | none => 1
      | some (e,k) => if k = 0 then g e else if k = 1 then pushPoly (L e) (g e) else pushPoly (R e) (g e)
    apply linearSufficient none _ F rfl
    apply (balance_iff L R v w F).mpr
    simpa [F, divergence] using hg

lemma computationSet_basic {ι ε : Type*} [Fintype ι] [Fintype ε] [DecidableEq ε]
    (L R : ε → AffineAction ι) (v w : Exponents ι) : WeakBasic (computationSet L R v w) := by
  apply basic_chartSet
  intro i
  rcases i with i|i
  · exact ⟨0, by simp [sample]⟩
  · by_cases hi : i = none
    · exact ⟨1, by simp [sample, hi]⟩
    · exact ⟨0, by simp [sample, hi]⟩


abbrev Extra (α : Type*) := Option (Option (Option α))

def oldInput {α : Type*} : Option α → Option (Extra α)
  | none => none
  | some i => some (some (some (some i)))

noncomputable def liftedParams {α : Type*} (base : Poly (Option α)) (n : ℕ)
    (u : Option α → ℝ) : Option (Extra α) → ℝ :=
  splitPoint (u none) (splitPoint 1 (splitPoint (atPoint u base) (splitPoint ((atPoint u base)^n)
    (fun i => u (some i)))))

noncomputable def specializeParams {α : Type*} (base : Poly (Option α)) (n : ℕ) :
    Option (Extra α) → Poly (Option α) :=
  splitPoint (MvPolynomial.X none) (splitPoint 1 (splitPoint base (splitPoint (base^n)
    (fun i => MvPolynomial.X (some i)))))

lemma eval_params {α : Type*} (base : Poly (Option α)) (n : ℕ) (u : Option α → ℝ) :
    (fun i => atPoint u (specializeParams base n i)) = liftedParams base n u := by
  funext i
  rcases i with _|i
  · exact atPoint_X _ _
  rcases i with _|i
  · exact map_one _
  rcases i with _|i
  · rfl
  rcases i with _|i
  · exact map_pow _ _ _
  · exact atPoint_X _ _

noncomputable def specChart {ι α : Type*} (base : Poly (Option α)) (n : ℕ)
    (c : Chart ι (Option (Extra α))) : Chart ι (Option α) :=
  ⟨fun i => substitute (specializeParams base n) (c.left i),
   fun i => substitute (specializeParams base n) (c.right i)⟩

lemma endpoints_spec {ι α : Type*} (f : ι → Poly (Option (Extra α))) (base : Poly (Option α))
    (n : ℕ) (u : Option α → ℝ) :
    endpoints (fun i => substitute (specializeParams base n) (f i)) u =
      endpoints f (liftedParams base n u) := by
  funext i
  exact (eval_substitute _ _ _).trans (congrArg (fun p => atPoint p (f i)) (eval_params base n u))

lemma old_lifted {α : Type*} (base : Poly (Option α)) (n : ℕ) (u : Option α → ℝ) :
    liftedParams base n u ∘ oldInput = u := by funext i; cases i <;> rfl

lemma lifted_box {α : Type*} (base : Poly (Option α)) (n : ℕ) (u : Option α → ℝ)
    (hu : u ∈ Set.univ.pi rayIntervals) (hz : |atPoint u base| ≤ 1) :
    liftedParams base n u ∈ Set.univ.pi rayIntervals := by
  intro i _
  rcases i with _|i
  · exact hu none (Set.mem_univ _)
  rcases i with _|i
  · change (-1 : ℝ) ≤ 1 ∧ 1 ≤ (1 : ℝ)
    norm_num
  rcases i with _|i
  · exact abs_le.mp hz
  rcases i with _|i
  · apply abs_le.mp
    change |(atPoint u base)^n| ≤ 1
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hz n
  · exact hu (some i) (Set.mem_univ _)

noncomputable def baseSlices {α ι : Type*} (C : List (Chart ι (Option (Extra α))))
    (test : ι → ℝ) (base : Poly (Option α)) : Set (JoinVar ι (Option (Extra α)) → ℝ) :=
  labeledRays {c | c ∈ C}
    {u | u ∈ Set.univ.pi rayIntervals ∧ u (some none) = 1 ∧
      u (some (some none)) = atPoint (u ∘ oldInput) base} test

lemma baseSlices_basic {α ι : Type*} [Fintype α] [Fintype ι] (C : List (Chart ι (Option (Extra α))))
    (test : ι → ℝ) (ht : ∀ i, ∃ z : ℤ, 2 * test i = (z:ℝ)) (base : Poly (Option α)) :
    WeakBasic (baseSlices C test base) := by
  let oldBase := substitute (fun i => MvPolynomial.X (oldInput i)) base
  obtain ⟨G, hG⟩ := clearChartCoordinate (ι := ι) oldBase (xParam (some (some none))) rayScale
  let U : Poly (JoinVar ι (Option (Extra α))) := xParam (some none) - rayScale
  let H := xTime ^ 2 * (G^2 + U^2)
  have heq : baseSlices C test base =
      labeledRays {c | c ∈ C} (Set.univ.pi rayIntervals) test ∩ {p | atPoint p H ≤ 0} := by
    ext p
    have hh (a b : ι → ℝ) (u : Option (Extra α) → ℝ) (t : ℝ) (ht' : 2 ≤ t) :
        atPoint (joinPoint a b u t) H ≤ 0 ↔
          u (some none) = 1 ∧ u (some (some none)) = atPoint (u ∘ oldInput) base := by
      let p := joinPoint a b u t
      let K := atPoint p rayScale
      have hn : K ≠ 0 := rayScale_ne p ht'
      have hpar (i : Option (Extra α)) : atPoint p (xParam i) = K*u i := by
        change atPoint p (xParam i) = atPoint p rayScale * u i
        rw [xParam,atPoint_X,eval_rayScale]; rfl
      have hs : atPoint p U = K*u (some none)-K := by change atPoint p (xParam _ - rayScale) = _; rw [map_sub,hpar]
      have hg := hG p ht'
      rw [recovering_join a b u t ht', hpar, eval_substitute] at hg
      simp only [atPoint_X] at hg
      have hg' : atPoint p G = 0 ↔ u (some (some none)) = atPoint (u ∘ oldInput) base := by
        exact hg.trans (mul_right_inj' hn)
      have hs' : atPoint p U = 0 ↔ u (some none) = 1 := by
        rw [hs,sub_eq_zero]
        simpa only [mul_one] using (mul_right_inj' hn (b := u (some none)) (c := 1))
      change atPoint p H ≤ 0 ↔ _
      rw [show atPoint p H = t^2*(atPoint p G^2+atPoint p U^2) by
        simp only [H,map_mul,map_add,map_pow,xTime,atPoint_X]; rfl]
      rw [← hs', ← hg']
      constructor
      · intro hh
        have hle : atPoint p G^2+atPoint p U^2 ≤ 0 := by
          apply le_of_mul_le_mul_left (a := t^2)
          · simpa only [mul_zero] using hh
          · positivity
        constructor <;> nlinarith [sq_nonneg (atPoint p G),sq_nonneg (atPoint p U)]
      · rintro ⟨h₁,h₂⟩
        simp [h₁,h₂]
    constructor
    · rintro (rfl | ⟨c,hc,u,⟨hu,h₁,h₂⟩,t,ht',rfl⟩)
      · exact ⟨Or.inl rfl,by simp [H,xTime,atPoint_X,joinPoint]⟩
      · exact ⟨Or.inr ⟨c,hc,u,hu,t,ht',rfl⟩,(hh _ _ _ _ ht').mpr ⟨h₁,h₂⟩⟩
    · rintro ⟨(rfl | ⟨c,hc,u,hu,t,ht',rfl⟩),hle⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c,hc,u,⟨hu,(hh _ _ _ _ ht').mp hle⟩,t,ht',rfl⟩
  rw [heq]
  exact basic_inter (basic_labeledRays _ _ ht) (basic_weak _)

def powTest {α ι : Type*} (p : JoinVar ι (Option (Extra α)) → ℝ) (n : ℕ) :=
  atPoint p (xParam (some (some (some none)))) * atPoint p (xParam (some none)) ^ n =
    atPoint p (xParam (some none)) * atPoint p (xParam (some (some none))) ^ n

lemma certOn_slices {α ι : Type*} (C : List (Chart ι (Option (Extra α))))
    (test : ι → ℝ) (base : Poly (Option α)) (n : ℕ)
    (hb : ∀ u ∈ Set.univ.pi rayIntervals, |atPoint u base| ≤ 1) :
    CertOn (baseSlices C test base ∩ {p | powTest p n}) ↔
      CertOn (labeledRays {c | c ∈ C.map (specChart base n)} (Set.univ.pi rayIntervals) test) := by
  let D := {u | ∃ x ∈ Set.univ.pi rayIntervals, liftedParams base n x = u}
  have heq : baseSlices C test base ∩ {p | powTest p n} = labeledRays {c | c ∈ C} D test := by
    ext p
    have H (a b : ι → ℝ) (u : Option (Extra α) → ℝ) (t : ℝ) (ht : 2 ≤ t) (h₁ : u (some none) = 1) :
        powTest (joinPoint a b u t) n ↔ u (some (some (some none))) = u (some (some none)) ^ n := by
      let k := t*(1-t)
      have hk : k ≠ 0 := mul_ne_zero (by linarith) (by linarith)
      simp only [powTest,xParam,atPoint_X,joinPoint]
      change k*u (some (some (some none)))*(k*u (some none))^n = k*u (some none)*(k*u (some (some none)))^n ↔ _
      rw [h₁,mul_one,mul_pow k (u (some (some none))),← mul_assoc]
      have h (z : ℝ) : k*z*k^n = (k*k^n)*z := by ring
      rw [h,mul_right_inj' (mul_ne_zero hk (pow_ne_zero _ hk))]
    constructor
    · rintro ⟨(rfl|⟨c,hc,u,⟨hu,h₁,h₂⟩,t,ht,rfl⟩),hP⟩
      · exact Or.inl rfl
      · have h₃ := (H _ _ _ _ ht h₁).mp hP
        refine Or.inr ⟨c,hc,u,⟨u ∘ oldInput,?_,?_⟩,t,ht,rfl⟩
        · intro i _
          cases i with
          | none => exact hu none (Set.mem_univ _)
          | some i => exact hu (oldInput (some i)) (Set.mem_univ _)
        · funext i
          rcases i with _|i
          · rfl
          rcases i with _|i
          · exact h₁.symm
          rcases i with _|i
          · exact h₂.symm
          rcases i with _|i
          · exact (h₃.trans (congrArg (fun z : ℝ => z^n) h₂)).symm
          · rfl
    · rintro (rfl|⟨c,hc,_,⟨u,hu,rfl⟩,t,ht,rfl⟩)
      · exact ⟨Or.inl rfl,by simp [powTest,xParam,atPoint_X,joinPoint]⟩
      · refine ⟨Or.inr ⟨c,hc,_,⟨lifted_box base n u hu (hb _ hu),rfl,?_⟩,t,ht,rfl⟩,
          (H _ _ _ _ ht rfl).mpr rfl⟩
        rw [old_lifted]
        rfl
  rw [heq,certOn_rays_iff,certOn_rays_iff]
  apply exists_congr
  intro h
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  constructor
  · intro H c hc u hu
    obtain ⟨c',hc',rfl⟩ := List.mem_map.mp hc
    simpa only [specChart,endpoints_spec] using H c' hc' _ ⟨u,hu,rfl⟩
  · rintro H c hc _ ⟨u,hu,rfl⟩
    have hh := H (specChart base n c) (List.mem_map.mpr ⟨c,hc,rfl⟩) u hu
    simpa only [specChart,endpoints_spec] using hh

-- All varying input data fit in two inequalities testing one equality between monomials.
def powTerms {d : ℕ} (a b k : Fin d) (n : ℕ) (s : ℤ) : List (ℤ × List (Fin d)) :=
  [(s,a :: List.replicate n k),(-s,k :: List.replicate n b)]

lemma eval_powTerms {d : ℕ} (a b k : Fin d) (n : ℕ) (s : ℤ) (p : Fin d → ℝ) :
    S_mo_21120.polynomialValue (powTerms a b k n s) p =
      (s:ℝ)*(p a * p k^n - p k * p b^n) := by
  simp [powTerms,S_mo_21120.polynomialValue,List.map_replicate,List.prod_replicate]
  ring

def powSystem {d : ℕ} (qs : List (S_mo_21120.Inequality d)) (a b k : Fin d) (n : ℕ) : S_mo_21120.System :=
  ⟨d,(false,powTerms a b k n 1)::(false,powTerms a b k n (-1))::qs⟩

lemma mem_addWeak {n : ℕ} (terms : List (ℤ × List (Fin n)))
    (ineqs : List (Inequality n)) (p : Fin n → ℝ) :
    p ∈ solutionSet ((false, terms) :: ineqs) ↔
      polynomialValue terms p ≤ 0 ∧ p ∈ solutionSet ineqs := by
  simpa only [solutionSet, Set.mem_ofPred_eq, Bool.false_eq_true, if_false] using
    (List.forall_mem_cons (a := (false, terms)) (l := ineqs)
      (p := fun q => if q.1 then polynomialValue q.2 p < 0 else
        polynomialValue q.2 p ≤ 0))

lemma powSystem_mem {d : ℕ} (qs : List (S_mo_21120.Inequality d)) (a b k : Fin d) (n : ℕ) (p : Fin d → ℝ) :
    p ∈ S_mo_21120.solutionSet (powSystem qs a b k n).2 ↔
      p ∈ S_mo_21120.solutionSet qs ∧ p a * p k^n = p k * p b^n := by
  change p ∈ solutionSet ((false,powTerms a b k n 1)::(false,powTerms a b k n (-1))::qs) ↔ _
  rw [mem_addWeak, mem_addWeak (powTerms a b k n (-1)) qs p,
    eval_powTerms a b k n 1 p,eval_powTerms a b k n (-1) p]
  norm_num only [Int.cast_one,Int.cast_neg,one_mul,neg_mul]
  constructor
  · rintro ⟨h₁,h₂,hq⟩
    exact ⟨hq,by linarith⟩
  · rintro ⟨hq,he⟩
    rw [he,sub_self]
    exact ⟨by norm_num,by norm_num,hq⟩

lemma powSystem_computable {d : ℕ} (qs : List (S_mo_21120.Inequality d)) (a b k : Fin d) :
    Computable fun n => Encodable.encode (powSystem qs a b k n) := by
  have rep (i : Fin d) : Primrec (fun n : ℕ => List.replicate n i) := by
    have H : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => List (Fin d)) [] (fun _ x => i::x) n) :=
      Primrec.nat_rec' Primrec.id (Primrec.const []) (show Primrec₂ (fun (_ : ℕ) (p : ℕ × List (Fin d)) => i :: p.2) from Primrec.list_cons.comp (Primrec.const i) (Primrec.snd.comp Primrec.snd))
    apply H.of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  have term (s : ℤ) (i j : Fin d) : Primrec (fun n : ℕ => (s,i :: List.replicate n j)) :=
    (Primrec.const s).pair (Primrec.list_cons.comp (Primrec.const i) (rep j))
  have side (s : ℤ) : Primrec (fun n : ℕ => (false,powTerms a b k n s)) :=
    (Primrec.const false).pair (Primrec.list_cons.comp (term s a k)
      (Primrec.list_cons.comp (term (-s) k b) (Primrec.const [])))
  have qs' := Primrec.list_cons.comp (side 1) (Primrec.list_cons.comp (side (-1)) (Primrec.const qs))
  change Computable (fun n : ℕ => Nat.pair (Encodable.encode d) (Encodable.encode _))
  have hpair : Primrec₂ Nat.pair := Primrec₂.natPair
  exact (hpair.comp (Primrec.const _) (Primrec.encode.comp qs')).to_comp

lemma uniform_slices {α ι : Type*} [Fintype α] [Fintype ι] (C : List (Chart ι (Option (Extra α))))
    (test : ι → ℝ) (ht : ∀ i, ∃ z : ℤ, 2 * test i = (z:ℝ)) (base : Poly (Option α))
    (hb : ∀ u ∈ Set.univ.pi rayIntervals, |atPoint u base| ≤ 1) :
    ∃ f : ℕ → S_mo_21120.System, Computable (fun n => Encodable.encode (f n)) ∧ ∀ n,
      HasCertificate (f n) ↔ CertOn (labeledRays {c | c ∈ C.map (specChart base n)} (Set.univ.pi rayIntervals) test) := by
  classical
  let e := Fintype.equivFin (JoinVar ι (Option (Extra α)))
  obtain ⟨qs,hqs⟩ := weakBasic_system (baseSlices_basic C test ht base) e
  let idx (i : Option (Extra α)) := e (some (.inr (.inr i)))
  let a := idx (some (some (some none)))
  let b := idx (some (some none))
  let k := idx (some none)
  refine ⟨powSystem qs a b k,powSystem_computable qs a b k,fun n => ?_⟩
  apply Iff.trans _ (certOn_slices C test base n hb)
  apply cert_transport _ e (powSystem qs a b k n).2
  intro p
  apply (powSystem_mem qs a b k n p).trans
  rw [hqs]
  apply and_congr_right
  intro _
  simp only [powTest,xParam,atPoint_X]
  rfl

noncomputable def enlarge {α : Type*} : Poly (Option α) →+* Poly (Option (Extra α)) :=
  substitute (fun i => MvPolynomial.X (oldInput i))

noncomputable def largeChart {ι α : Type*} (c : Chart ι (Option α)) : Chart ι (Option (Extra α)) :=
  ⟨fun i => enlarge (c.left i),fun i => enlarge (c.right i)⟩

lemma spec_enlarge {α : Type*} (base : Poly (Option α)) (n : ℕ) (g : Poly (Option α)) :
    substitute (specializeParams base n) (enlarge g) = g := by
  rw [enlarge,substitute_substitute]
  have H (i : Option α) : substitute (specializeParams base n) (MvPolynomial.X (oldInput i)) = MvPolynomial.X i := by
    rw [substitute_X]
    cases i <;> rfl
  simp only [H,substitute_vars]

lemma spec_largeChart {ι α : Type*} (base : Poly (Option α)) (n : ℕ) (c : Chart ι (Option α)) :
    specChart base n (largeChart c) = c := by
  cases c
  simp [specChart,largeChart,spec_enlarge]

noncomputable def finalLift {ι : Type*} (g : Poly ι) : Poly (Option (Param ι)) :=
  substitute (fun i => MvPolynomial.X (some i)) (liftParam g)

def baseSlot {ι : Type*} (i : ι) : Option (Param ι) := some (some (some i))

lemma finalLift_eq {ι : Type*} (g : Poly ι) :
    finalLift g = substitute (fun i => MvPolynomial.X (baseSlot i)) g := by
  simp only [finalLift,liftParam,substitute_substitute,substitute_X,baseSlot]

lemma mono_add {ι : Type*} (a b : Exponents ι) : mono (a+b) = mono a * mono b := by
  change _ = AddMonoidAlgebra.single a (1:ℤ)*AddMonoidAlgebra.single b 1
  rw [AddMonoidAlgebra.single_mul_single,one_mul]
  rfl

lemma mono_zero {ι : Type*} : mono (0 : Exponents ι) = 1 := rfl

lemma mono_nsmul {ι : Type*} (n : ℕ) (a : Exponents ι) : mono (n • a) = mono a ^ n := by
  induction n with
  | zero => simp [mono_zero]
  | succ n ih => rw [succ_nsmul,mono_add,ih,pow_succ]

lemma eval_mono_bound {ι : Type*} (a : Exponents ι) (u : ι → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    |atPoint u (mono a)| ≤ 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mono_zero]
  | add a b ih ik =>
    rw [mono_add,map_mul,abs_mul]
    simpa using mul_le_mul ih ik (abs_nonneg _) zero_le_one
  | single i n =>
    have hh : Finsupp.single i n = n • Finsupp.single i 1 := by
      classical
      ext j
      by_cases hj : i=j <;> simp [Finsupp.single_apply,hj,eq_comm]
    rw [hh,mono_nsmul,map_pow,abs_pow]
    change |atPoint u (MvPolynomial.X i)|^n ≤ 1
    rw [atPoint_X]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hu i) n

noncomputable def balanceChart {ι ε : Type*} [Fintype ε] [DecidableEq ε] (v w : Exponents ι) :
    Chart (Option (Marked ι (Channels ε))) (Option (Param ι)) :=
  liftChart (tangentChart none (collectSide,oneSide MvPolynomial.X none (mono v-mono w)))

noncomputable def powerChart {ι ε : Type*} [Fintype ε] [DecidableEq ε] (v w : Exponents ι) :
    Chart (Option (Marked ι (Channels ε))) (Option (Extra (Param ι))) :=
  let fixed := largeChart (balanceChart (ε := ε) v w)
  ⟨fixed.left,fun j =>
    match j with
    | some (.inr none) =>
      MvPolynomial.X (oldInput (some (some none))) +
        MvPolynomial.X (oldInput (some none)) *
        (enlarge (finalLift (mono v)) * MvPolynomial.X (some (some (some none))) - enlarge (finalLift (mono w)))
    | none => MvPolynomial.X (oldInput none)
    | some (.inl i) => MvPolynomial.X (oldInput (baseSlot i))
    | some (.inr (some _)) => 0⟩

lemma chart_ext {ι κ : Type*} {c d : Chart ι κ}
    (hL : c.left = d.left) (hR : c.right = d.right) : c = d := by
  cases c
  cases d
  congr

lemma balanceChart_marker {ι ε : Type*} [Fintype ε] [DecidableEq ε] (v w : Exponents ι) :
    (balanceChart (ε := ε) v w).right (some (.inr none)) =
      MvPolynomial.X (some (some none)) + MvPolynomial.X (some none) *
        (finalLift (mono v) - finalLift (mono w)) := by
  simp only [balanceChart,liftChart,extendChart,splitPoint,tangentChart,tangentMap,
    oneSide,Pi.single_eq_same,if_true,map_add,map_mul,map_sub,substitute_X,finalLift]

lemma balanceChart_w {ι ε : Type*} [Fintype ε] [DecidableEq ε] (v w : Exponents ι) :
    (balanceChart (ε := ε) v w).right none = MvPolynomial.X none := rfl

lemma balanceChart_x {ι ε : Type*} [Fintype ε] [DecidableEq ε] (v w : Exponents ι) (i : ι) :
    (balanceChart (ε := ε) v w).right (some (.inl i)) = MvPolynomial.X (baseSlot i) := by
  simp only [balanceChart,liftChart,extendChart,tangentChart,tangentMap,oneSide,splitPoint,
    liftParam,substitute_X,baseSlot]

lemma balanceChart_zero {ι ε : Type*} [Fintype ε] [DecidableEq ε] (v w : Exponents ι) (j : ε × Fin 3) :
    (balanceChart (ε := ε) v w).right (some (.inr (some j))) = 0 := by
  simp only [balanceChart,liftChart,extendChart,splitPoint,tangentChart,tangentMap,oneSide,
    Pi.single_apply,Option.some_ne_none,ite_false,liftParam,map_zero,mul_zero,add_zero]

set_option maxHeartbeats 600000 in
lemma spec_powerChart {ι ε : Type*} [Fintype ε] [DecidableEq ε]
    (v w b : Exponents ι) (n : ℕ) :
    specChart (finalLift (mono b)) n (powerChart (ε := ε) v w) = balanceChart (v+n • b) w := by
  classical
  let B := finalLift (mono b)
  let c := balanceChart (ε := ε) v w
  let c' := balanceChart (ε := ε) (v+n • b) w
  apply chart_ext
  · funext j
    change substitute (specializeParams B n) (enlarge (c.left j)) = c'.left j
    rw [spec_enlarge]
    rfl
  · funext j
    rcases j with _|j
    · rw [balanceChart_w]
      change substitute _ (MvPolynomial.X (oldInput none)) = _
      rw [substitute_X]
      rfl
    rcases j with j|j
    · rw [balanceChart_x]
      change substitute _ (MvPolynomial.X (oldInput (baseSlot j))) = _
      rw [substitute_X]
      rfl
    rcases j with _|j
    · rw [balanceChart_marker]
      change substitute (specializeParams B n) (MvPolynomial.X (oldInput (some (some none))) +
        MvPolynomial.X (oldInput (some none)) * (enlarge (finalLift (mono v)) *
        MvPolynomial.X (some (some (some none))) - enlarge (finalLift (mono w)))) = _
      simp only [map_add,map_mul,map_sub,substitute_X,spec_enlarge]
      change MvPolynomial.X (some (some none)) + MvPolynomial.X (some none) *
        (finalLift (mono v) * finalLift (mono b)^n - finalLift (mono w)) = _
      rw [mono_add,mono_nsmul]
      simp only [finalLift,liftParam,map_mul,map_pow]
    · rw [balanceChart_zero]
      exact map_zero _
  
-- The starting exponent varies along an arithmetic progression in a fixed graph.
lemma graphFamily {ι ε : Type} [Fintype ι] [Fintype ε] [DecidableEq ε]
    (L R : ε → AffineAction ι) (v w b : Exponents ι) :
    ∃ f : ℕ → S_mo_21120.System, Computable (fun n => Encodable.encode (f n)) ∧ ∀ n,
      HasCertificate (f n) ↔ Relation.EqvGen (Adjacent L R) (v+n • b) w := by
  classical
  let pre := ((normalizeChart (ι := ι) (none : Channels ε)) ::
    Finset.univ.toList.map (identifyChart (ι := ι) (none : Channels ε))).map liftChart
  let post := ((Finset.univ.toList.flatMap (fun e => [edgeSide (L e) e 1,edgeSide (R e) e 2])).map
    (tangentChart (none : Channels ε))).map liftChart
  let C := (pre.map largeChart) ++ powerChart (ε := ε) v w :: (post.map largeChart)
  let B := finalLift (mono b)
  let test := splitPoint 0 (sample (ι := ι) (none : Channels ε))
  have ht (i) : ∃ z : ℤ, 2 * test i = (z:ℝ) := by
    rcases i with _|i
    · exact ⟨0,by simp [test,splitPoint]⟩
    rcases i with i|i
    · exact ⟨0,by simp [test,splitPoint,sample]⟩
    rcases i with _|i
    · exact ⟨1,by simp [test,splitPoint,sample]⟩
    · exact ⟨0,by simp [test,splitPoint,sample]⟩
  have hb (u : Option (Param ι) → ℝ) (hu : u ∈ Set.univ.pi rayIntervals) : |atPoint u B| ≤ 1 := by
    rw [show B = _ from finalLift_eq (mono b),eval_substitute]
    apply eval_mono_bound
    intro i
    rw [atPoint_X]
    exact abs_le.mpr (hu (baseSlot i) (Set.mem_univ _))
  obtain ⟨f,hf,hs⟩ := uniform_slices C test ht B hb
  refine ⟨f,hf,fun n => (hs n).trans ?_⟩
  apply Iff.trans _ (certificate_iff_connected L R (v+n • b) w)
  have he : C.map (specChart B n) = (linearCharts none (balanceRelations L R (v+n • b) w)).map liftChart := by
    simp [C,pre,post,B,linearCharts,balanceRelations,List.map_append,List.map_map,Function.comp_def,
      spec_largeChart,spec_powerChart,balanceChart]
  unfold computationSet chartSet
  rw [he]
  have hm (l : List (Chart (Marked ι (Channels ε)) (Param ι))) :
      {p | p ∈ l.map liftChart} = liftChart '' {c | c ∈ l} := by
    ext x
    simp
  rw [hm]

namespace StackEncoding
open Turing PartrecToTM2
abbrev Cell := K' → ℕ
abbrev Stacks := K' → List Γ'

def symbols : List Γ' := [.consₗ, .cons, .bit0, .bit1]
instance : Fintype Γ' := Fintype.ofList symbols (by intro a; cases a <;> decide)
instance : Fintype K' := Fintype.ofList [.main,.rev,.aux,.stack] (by intro a; cases a <;> decide)

def digit : Γ' → ℕ
  | .consₗ => 0
  | .cons => 1
  | .bit0 => 2
  | .bit1 => 3

def pack : List Γ' → ℕ
  | [] => 0
  | a :: xs => 4 * pack xs + digit a + 1

lemma digit_bound (a : Γ') : digit a < 4 := by cases a <;> decide

lemma pack_injective : Function.Injective pack := by
  intro xs
  induction xs with
  | nil =>
    intro ys he
    cases ys with
    | nil => rfl
    | cons b ys => simp [pack] at he
  | cons a xs ih =>
    intro ys he
    cases ys with
    | nil => simp [pack] at he
    | cons b ys =>
      simp only [pack] at he
      have ha := digit_bound a
      have hb := digit_bound b
      have hh : digit a = digit b := by omega
      have hab : a = b := by cases a <;> cases b <;> simp_all [digit]
      simpa [hab] using congrArg (List.cons b) (ih (by omega))

lemma pack_surjective : Function.Surjective pack := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨[], rfl⟩
    | succ n =>
      obtain ⟨xs, hxs⟩ := ih (n/4) (by omega)
      have hd : n%4 < 4 := by omega
      have he : ∃ a : Γ', digit a = n%4 := by
        generalize n%4 = d at *
        interval_cases d
        · exact ⟨.consₗ,rfl⟩
        · exact ⟨.cons,rfl⟩
        · exact ⟨.bit0,rfl⟩
        · exact ⟨.bit1,rfl⟩
      obtain ⟨a, ha⟩ := he
      exact ⟨a::xs, by simp only [pack, hxs, ha]; omega⟩

noncomputable def packEquiv : List Γ' ≃ ℕ := Equiv.ofBijective pack ⟨pack_injective,pack_surjective⟩
noncomputable def encodeStacks (s : Stacks) : Cell := fun k => pack (s k)
noncomputable def decodeStacks (x : Cell) : Stacks := fun k => packEquiv.symm (x k)

lemma encode_decode (x : Cell) : encodeStacks (decodeStacks x) = x :=
  funext fun _ => packEquiv.apply_symm_apply _

lemma decode_encode (s : Stacks) : decodeStacks (encodeStacks s) = s :=
  funext fun _ => packEquiv.symm_apply_apply _

-- Stack digits encode push and pop as affine relations on natural numbers.
def SemiRel (r : Stacks → Stacks → Prop) : Prop :=
  IsSemilinearSet {p : Cell × Cell | r (decodeStacks p.1) (decodeStacks p.2)}

lemma semi_iff {r s : Stacks → Stacks → Prop} (h : ∀ a b, r a b ↔ s a b) :
    SemiRel r ↔ SemiRel s := by
  unfold SemiRel
  simp only [h]

lemma semi_or {r s : Stacks → Stacks → Prop} (hr : SemiRel r) (hs : SemiRel s) :
    SemiRel fun a b => r a b ∨ s a b := hr.union hs

lemma semi_symbol {r : Γ' → Stacks → Stacks → Prop} (hr : ∀ a, SemiRel (r a)) :
    SemiRel fun a b => ∃ j, r j a b := by
  unfold SemiRel at *
  convert IsSemilinearSet.iUnion hr using 1
  ext p
  simp

lemma semi_comp {r s : Stacks → Stacks → Prop} (hr : SemiRel r) (hs : SemiRel s) :
    SemiRel fun a c => ∃ b, r a b ∧ s b c := by
  let X := Cell × Cell × Cell
  let xy : X →+ Cell × Cell := ⟨⟨fun p => (p.1,p.2.1),rfl⟩,fun _ _ => rfl⟩
  let yz : X →+ Cell × Cell := AddMonoidHom.snd _ _
  let xz : X →+ Cell × Cell := ⟨⟨fun p => (p.1,p.2.2),rfl⟩,fun _ _ => rfl⟩
  have hh := ((IsSemilinearSet.preimage hr xy).inter (IsSemilinearSet.preimage hs yz)).image xz
  apply Eq.mp (congrArg IsSemilinearSet ?_) hh
  ext p
  constructor
  · rintro ⟨⟨a,b,c⟩, ⟨h₁,h₂⟩,rfl⟩
    exact ⟨decodeStacks b,h₁,h₂⟩
  · rintro ⟨b,hb,hc⟩
    refine ⟨(p.1,encodeStacks b,p.2), ?_, rfl⟩
    change r (decodeStacks p.1) (decodeStacks (encodeStacks b)) ∧ s (decodeStacks (encodeStacks b)) (decodeStacks p.2)
    rw [decode_encode]
    exact ⟨hb,hc⟩

def pushStack (k : K') (a : Γ') (s : Stacks) : Stacks := Function.update s k (a :: s k)

def timesBase (k : K') : Cell →+ Cell where
  toFun x := fun j => if j = k then 4*x j else x j
  map_zero' := by funext j; by_cases h : j=k <;> simp [h]
  map_add' x y := by funext j; by_cases h : j=k <;> simp [h, mul_add]

lemma encode_push (k : K') (a : Γ') (s : Stacks) :
    encodeStacks (pushStack k a s) = Pi.single k (digit a+1) + timesBase k (encodeStacks s) := by
  funext j
  by_cases hj : j=k
  · subst j
    simp [encodeStacks,pushStack,timesBase,pack, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  · simp [encodeStacks,pushStack,timesBase,hj,Pi.single_apply,Ne.symm]

lemma semi_push (k : K') (a : Γ') : SemiRel fun s t => t = pushStack k a s := by
  let f : Cell × Cell →+ Cell := AddMonoidHom.snd _ _
  let g : Cell × Cell →+ Cell := (timesBase k).comp (AddMonoidHom.fst _ _)
  have hh := isSemilinearSet_setOf_eq (0 : Cell) (Pi.single k (digit a+1)) f g
  apply Eq.mp (congrArg IsSemilinearSet ?_) hh
  ext p
  change 0+p.2 = _ ↔ decodeStacks p.2 = _
  rw [zero_add]
  change p.2 = Pi.single k (digit a+1) + timesBase k p.1 ↔ _
  constructor
  · intro h
    apply_fun encodeStacks
    · simpa only [encode_push,encode_decode] using h
    · intro _ _ he
      simpa only [decode_encode] using congrArg decodeStacks he
  · intro h
    simpa only [encode_push,encode_decode] using congrArg encodeStacks h

lemma semi_same : SemiRel fun s t => s = t := by
  let f := AddMonoidHom.fst Cell Cell
  let g := AddMonoidHom.snd Cell Cell
  have hh := isSemilinearSet_setOf_eq (0 : Cell) 0 f g
  apply Eq.mp (congrArg IsSemilinearSet ?_) hh
  ext p
  change 0+p.1 = 0+p.2 ↔ decodeStacks p.1 = decodeStacks p.2
  simp only [zero_add]
  exact ⟨congrArg _, fun h => by simpa only [encode_decode] using congrArg encodeStacks h⟩

lemma semi_reverse {r : Stacks → Stacks → Prop} (hr : SemiRel r) :
    SemiRel fun a b => r b a :=
  hr.preimage (show Cell × Cell →+ Cell × Cell from ⟨⟨Prod.swap,rfl⟩, fun _ _ => rfl⟩)

lemma semi_emptyAt (k : K') : SemiRel fun s t => s k = [] ∧ s = t := by
  let f : Cell × Cell →+ ℕ := (Pi.evalAddMonoidHom _ k).comp (AddMonoidHom.fst _ _)
  have hh := (isSemilinearSet_setOf_eq (0:ℕ) 0 f (0 : Cell × Cell →+ ℕ)).inter semi_same
  apply Eq.mp (congrArg IsSemilinearSet ?_) hh
  ext p
  change (0+p.1 k=0+0 ∧ _) ↔ _
  simp only [zero_add, Set.mem_setOf_eq]
  have he : p.1 k = 0 ↔ decodeStacks p.1 k = [] := by
    change _ ↔ packEquiv.symm _ = _
    rw [Equiv.symm_apply_eq]
    rfl
  rw [he]

lemma semi_nonemptyHead (k : K') (a : Γ') : SemiRel fun s t => (s k).head? = some a ∧ s=t := by
  have hh := semi_comp (semi_reverse (semi_push k a)) (semi_push k a)
  apply (semi_iff (r := fun s t => ∃ b, s = pushStack k a b ∧ t = pushStack k a b) ?_).mp hh
  intro s t
  constructor
  · rintro ⟨b,rfl,rfl⟩
    simp [pushStack]
  · rintro ⟨h,rfl⟩
    let b := Function.update s k (s k).tail
    have H : s = pushStack k a b := by
      funext j
      by_cases hj : j=k
      · subst j
        simp only [pushStack,b,Function.update_self]
        cases he : s k <;> simp_all
      · simp [pushStack,b,hj]
    exact ⟨b,H,H⟩


def Runs (q : Stmt') (v : Option Γ') (l : Option Λ') (w : Option Γ') (s t : Stacks) : Prop :=
  Turing.TM2.stepAux q v s = ⟨l,w,t⟩

lemma semi_runs (q : Stmt') (v : Option Γ') (l : Option Λ') (w : Option Γ') :
    SemiRel (Runs q v l w) := by
  classical
  induction q generalizing v with
  | push k f q ih =>
    apply (semi_iff ?_).mp (semi_comp (semi_push k (f v)) (ih v))
    intro s t
    simp [Runs, Turing.TM2.stepAux,pushStack]
  | load f q ih => exact ih (f v)
  | branch f a b ha hb =>
    cases h : f v with
    | false => simpa [SemiRel, Runs,Turing.TM2.stepAux,h] using hb v
    | true => simpa [SemiRel, Runs,Turing.TM2.stepAux,h] using ha v
  | goto f =>
    by_cases h : some (f v) = l ∧ v = w
    · obtain ⟨rfl,rfl⟩ := h
      simpa [SemiRel, Runs,Turing.TM2.stepAux] using semi_same
    · unfold SemiRel Runs
      convert (IsSemilinearSet.empty (M := Cell × Cell)) using 1
      ext p
      simp [Turing.TM2.stepAux]
      tauto
  | halt =>
    by_cases h : (none : Option Λ') = l ∧ v = w
    · obtain ⟨rfl,rfl⟩ := h
      simpa [SemiRel, Runs,Turing.TM2.stepAux] using semi_same
    · unfold SemiRel Runs
      convert (IsSemilinearSet.empty (M := Cell × Cell)) using 1
      ext p
      simp [Turing.TM2.stepAux]
      tauto
  | peek k f q ih =>
    have h₀ := semi_comp (semi_emptyAt k) (ih (f v none))
    have h₁ := semi_symbol (fun a => semi_comp (semi_nonemptyHead k a) (ih (f v (some a))))
    apply (semi_iff ?_).mp (semi_or h₀ h₁)
    intro s t
    simp only [Runs,Turing.TM2.stepAux]
    cases he : s k with
    | nil => simp [he]
    | cons a xs => simp [he]
  | pop k f q ih =>
    have h₀ := semi_comp (semi_emptyAt k) (ih (f v none))
    have h₁ := semi_symbol (fun a => semi_comp (semi_reverse (semi_push k a)) (ih (f v (some a))))
    apply (semi_iff ?_).mp (semi_or h₀ h₁)
    intro s t
    change ((∃ b, (s k = [] ∧ s = b) ∧ Runs q (f v none) l w b t) ∨
      ∃ a b, s = pushStack k a b ∧ Runs q (f v (some a)) l w b t) ↔ _
    constructor
    · rintro (⟨b,⟨he,rfl⟩,hb⟩|⟨a,b,rfl,hb⟩)
      · have hu : Function.update s k [] = s := by rw [← he]; exact Function.update_eq_self _ _
        simpa [Runs,Turing.TM2.stepAux,he,hu] using hb
      · simpa [Runs,Turing.TM2.stepAux,pushStack,Function.update_idem] using hb
    · intro hh
      cases he : s k with
      | nil =>
        left
        refine ⟨s,⟨rfl,rfl⟩,?_⟩
        have hu : Function.update s k [] = s := by rw [← he]; exact Function.update_eq_self _ _
        simpa [Runs,Turing.TM2.stepAux,he,hu] using hh
      | cons a xs =>
        right
        let b := Function.update s k xs
        refine ⟨a,b,?_,?_⟩
        · funext j
          by_cases hj : j=k
          · subst j
            simp [b,pushStack,he]
          · simp [b,pushStack,hj]
        · simpa [Runs,Turing.TM2.stepAux,b,he] using hh


abbrev Vtx := ℕ × Cell
abbrev Cfg := Turing.PartrecToTM2.Cfg'

noncomputable def ctrlTag (S : Finset Λ') (l : Option Λ') (v : Option Γ') : ℕ :=
  ((Finset.insertNone S).product (Finset.univ : Finset (Option Γ'))).toList.idxOf (l,v)

noncomputable def configPoint (S : Finset Λ') (c : Cfg) : Vtx :=
  (ctrlTag S c.l c.var, encodeStacks c.stk)

lemma tag_inj (S : Finset Λ') {l l' : Option Λ'} {v v' : Option Γ'}
    (hl : l ∈ Finset.insertNone S) (hl' : l' ∈ Finset.insertNone S)
    (h : ctrlTag S l v = ctrlTag S l' v') : (l,v) = (l',v') := by
  let L := ((Finset.insertNone S).product (Finset.univ : Finset (Option Γ'))).toList
  have ha : (l,v) ∈ L := by simp [L,hl]
  have hb : (l',v') ∈ L := by simp [L,hl']
  change L.idxOf _ = L.idxOf _ at h
  have HH := congrArg (fun i => L[i]?) h
  simpa only [List.getElem?_idxOf ha,List.getElem?_idxOf hb, Option.some.injEq] using HH

lemma config_inj (S : Finset Λ') (c c' : Cfg) (hl : c.l ∈ Finset.insertNone S)
    (hl' : c'.l ∈ Finset.insertNone S) (h : configPoint S c = configPoint S c') : c = c' := by
  obtain ⟨hlv, hstk⟩ := Prod.mk.inj h
  have hh := tag_inj S hl hl' hlv
  have hs : c.stk = c'.stk := by simpa only [decode_encode] using congrArg decodeStacks hstk
  cases c
  cases c'
  simp_all <;> rfl

def configEdges (M : Λ' → Stmt') (S : Finset Λ') : Set (Vtx × Vtx) :=
  {p | ∃ c c' : Cfg, c.l ∈ Finset.insertNone S ∧ c'.l ∈ Finset.insertNone S ∧
    c' ∈ Turing.TM2.step M c ∧ configPoint S c = p.1 ∧ configPoint S c' = p.2}

lemma tag_semilinear (u v : ℕ) {A : Set (Cell × Cell)} (hA : IsSemilinearSet A) :
    IsSemilinearSet ((fun q : Cell × Cell => ((u,q.1),(v,q.2))) '' A) := by
  let f : Cell × Cell →+ Vtx × Vtx := ⟨⟨fun q => ((0,q.1),(0,q.2)),rfl⟩,fun _ _ => rfl⟩
  have hh := (hA.image f).vadd ((u,0),(v,0))
  apply Eq.mp (congrArg IsSemilinearSet ?_) hh
  ext p
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,hq,by simp [f, Prod.mk_add_mk, vadd_eq_add]⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨f q,⟨q,hq,rfl⟩,by simp [f,Prod.mk_add_mk,vadd_eq_add]⟩

lemma configEdges_semi (M : Λ' → Stmt') (S : Finset Λ') : IsSemilinearSet (configEdges M S) := by
  classical
  let E := (↑S : Type) × Option Γ' × (↑(Finset.insertNone S) : Type) × Option Γ'
  let block (e : E) : Set (Vtx × Vtx) :=
    (fun q : Cell × Cell => ((ctrlTag S (some e.1) e.2.1,q.1),
      (ctrlTag S e.2.2.1 e.2.2.2,q.2))) ''
      {p | Runs (M e.1) e.2.1 e.2.2.1 e.2.2.2 (decodeStacks p.1) (decodeStacks p.2)}
  have hb (e : E) : IsSemilinearSet (block e) := tag_semilinear _ _ (semi_runs _ _ _ _)
  have heq : configEdges M S = ⋃ e : E, block e := by
    ext p
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨⟨l,v,st⟩,⟨l',v',st'⟩,hl,hl',hstep,he,he'⟩
      cases l with
      | none => exact False.elim (Option.not_mem_none _ hstep)
      | some l =>
        have hlS : l ∈ S := by simpa using hl
        refine ⟨(⟨l,hlS⟩,v,⟨l',hl'⟩,v'),(encodeStacks st,encodeStacks st'),?_,?_⟩
        · change Runs _ _ _ _ _ _
          rw [decode_encode,decode_encode]
          exact Option.mem_some_iff.mp hstep
        · exact Prod.ext he he'
    · rintro ⟨⟨⟨l,hl⟩,v,⟨l',hl'⟩,v'⟩,⟨x,y⟩,h,rfl⟩
      refine ⟨⟨some l,v,decodeStacks x⟩,⟨l',v',decodeStacks y⟩,by simpa using hl,hl',?_,?_,?_⟩
      · exact Option.mem_some_iff.mpr h
      · simp [configPoint,encode_decode]
      · simp [configPoint,encode_decode]
  rw [heq]
  exact IsSemilinearSet.iUnion hb

lemma configConnectivity [ihab : Inhabited Λ'] (M : Λ' → Stmt') (S : Finset Λ') (hs : Turing.TM2.Supports M S)
    (c t : Cfg) (hc : c.l ∈ Finset.insertNone S) (ht : t.l = none) :
    Relation.EqvGen (fun x y => (x,y) ∈ configEdges M S) (configPoint S c) (configPoint S t) ↔
      t ∈ StateTransition.eval (Turing.TM2.step M) c := by
  let f := Turing.TM2.step M
  have htS : t.l ∈ Finset.insertNone S := by simp [ht]
  have ht0 : f t = none := by cases t; simp_all [f,Turing.TM2.step]
  constructor
  · let P (x : Vtx) := ∃ b : Cfg, b.l ∈ Finset.insertNone S ∧ configPoint S b = x ∧ t ∈ StateTransition.eval f b
    have H (x y : Vtx) (h : Relation.EqvGen (fun x y => (x,y) ∈ configEdges M S) x y) : P x ↔ P y := by
      induction h with
      | rel x y hp =>
        obtain ⟨b,b',hb,hb',hs',rfl,rfl⟩ := hp
        have ha : StateTransition.Reaches f b b' := Relation.ReflTransGen.single hs'
        have he := StateTransition.reaches_eval ha
        constructor
        · rintro ⟨u,hu,hu',hv⟩
          obtain rfl := config_inj S _ _ hu hb hu'
          exact ⟨b',hb',rfl,he ▸ hv⟩
        · rintro ⟨u,hu,hu',hv⟩
          obtain rfl := config_inj S _ _ hu hb' hu'
          exact ⟨b,hb,rfl,he.symm ▸ hv⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ik => exact ih.trans ik
    intro h
    obtain ⟨u,hu,he,hv⟩ := (H _ _ h).mpr ⟨t,htS,rfl,StateTransition.mem_eval.mpr ⟨.refl,ht0⟩⟩
    obtain rfl := config_inj S _ _ hu hc he
    exact hv
  · intro hm
    have hh := (StateTransition.mem_eval.mp hm).1
    have haux {u : Cfg} (hu : StateTransition.Reaches f c u) : u.l ∈ Finset.insertNone S ∧
        Relation.EqvGen (fun x y => (x,y) ∈ configEdges M S) (configPoint S c) (configPoint S u) := by
      induction hu with
      | refl => exact ⟨hc,.refl _⟩
      | @tail a b _ hab ih =>
        have hb := Turing.TM2.step_supports M hs hab ih.1
        exact ⟨hb,.trans _ _ _ ih.2 (.rel _ _ ⟨a,b,ih.1,hb,hab,rfl,rfl⟩)⟩
    exact (haux hh).2

lemma supportFor (c : Turing.ToPartrec.Code) : ∃ S : Finset Λ',
    (let _ : Inhabited Λ' := ⟨trNormal c .halt⟩; Turing.TM2.Supports tr S) ∧ trNormal c .halt ∈ S :=
  ⟨_,tr_supports c .halt,(tr_supports c .halt).1⟩

def inputNumber (n : ℕ) := pack (trList [n])

lemma inputNumber_step (n : ℕ) (hn : 2 ≤ n) :
    inputNumber n = 4*inputNumber (n/2) + n%2 + 3 := by
  have H (q : PosNum) : inputNumber ((Num.pos q : Num) : ℕ) = pack (trPosNum q ++ [.cons]) := by
    simp only [inputNumber,trList.eq_2,trList.eq_1,trNat,Num.of_to_nat,trNum]
  suffices hs : ∀ u : Num, 2 ≤ (u:ℕ) → inputNumber (u:ℕ) = 4*inputNumber ((u:ℕ)/2) + (u:ℕ)%2+3 by
    simpa only [Num.to_of_nat] using hs (n : Num) (by rwa [Num.to_of_nat])
  intro u
  cases u with
  | zero => intro hn; exact False.elim (by norm_num at hn)
  | pos q =>
    cases q with
    | one => intro hn; exact False.elim (by norm_num at hn)
    | bit0 q =>
      intro _
      have hx : ((Num.pos q.bit0 : Num) : ℕ) = 2*(q:ℕ) := by simp [two_mul]
      have hh : ((Num.pos q.bit0 : Num) : ℕ)/2 = (Num.pos q : ℕ) := by rw [hx,Num.cast_pos]; omega
      rw [hh,H,H,hx,trPosNum.eq_2]
      simp only [List.cons_append,pack,digit]
      omega
    | bit1 q =>
      intro _
      have hx : ((Num.pos q.bit1 : Num) : ℕ) = 2*(q:ℕ)+1 := by simp [two_mul]
      have hh : ((Num.pos q.bit1 : Num) : ℕ)/2 = (Num.pos q : ℕ) := by rw [hx,Num.cast_pos]; omega
      rw [hh,H,H,hx,trPosNum.eq_3]
      simp only [List.cons_append,pack,digit]
      omega

lemma inputNumber_primrec : Primrec inputNumber := by
  let g (l : List ℕ) := if l.length < 2 then some (if l.length = 0 then inputNumber 0 else inputNumber 1)
    else l[l.length/2]?.map (fun x => 4*x+l.length%2+3)
  have hg : Primrec g := by
    apply Primrec.ite (Primrec.nat_lt.comp Primrec.list_length (Primrec.const 2))
    · apply Primrec.option_some.comp
      exact Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0)) (Primrec.const _) (Primrec.const _)
    · apply Primrec.option_map (Primrec.list_getElem?.comp Primrec.id (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)))
      exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
        (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 2))) (Primrec.const 3)
  have H := Primrec.nat_strong_rec (fun _ : Unit => inputNumber) (show Primrec₂ (fun (_ : Unit) (l : List ℕ) => g l) from hg.comp Primrec.snd)
    (show ∀ (_ : Unit) n, g ((List.range n).map inputNumber) = some (inputNumber n) by
      intro _ n
      simp only [g,List.length_map,List.length_range]
      split_ifs with h h'
      · subst n; rfl
      · have : n=1 := by omega
        subst n; rfl
      · have hd : n/2 < n := by omega
        rw [List.getElem?_map,List.getElem?_range hd]
        simp [inputNumber_step n (by omega)])
  exact H.comp (Primrec.const ()) Primrec.id

end StackEncoding
lemma universalMachine :
    ∃ c : Turing.ToPartrec.Code, ∀ b : Nat.Partrec.Code,
      Turing.PartrecToTM2.halt [0] ∈ StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
        (Turing.PartrecToTM2.init c [Encodable.encode b]) ↔ (b.eval 0).Dom := by
  let f := fun n : ℕ => Part.map (fun _ : ℕ => 0) ((Denumerable.ofNat Nat.Partrec.Code n).eval 0)
  have hpart : Partrec f := (Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)).map
    (Computable.const 0)
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hpart)
  refine ⟨c, fun b => ?_⟩
  let v : List.Vector ℕ 1 := ⟨[Encodable.encode b],rfl⟩
  rw [Turing.PartrecToTM2.tr_eval, show [Encodable.encode b] = v.val from rfl, hc]
  change _ ∈ Part.map _ (Part.map (fun x : ℕ => [x]) (f (Encodable.encode b))) ↔ _
  simp only [f, Denumerable.ofNat_encode, Part.mem_map_iff]
  constructor
  · rintro ⟨_,⟨_,⟨a, ha,rfl⟩,rfl⟩,_⟩
    exact ha.1
  · intro h
    exact ⟨[0],⟨0,⟨_,Part.get_mem h,rfl⟩,rfl⟩,rfl⟩

abbrev Storage := StackEncoding.Vtx

noncomputable def toExponent {ι : Type*} [Finite ι] (u : ι → ℕ) : Exponents ι :=
  Finsupp.equivFunOnFinite.symm u

lemma toExponent_apply {ι : Type*} [Finite ι] (u : ι → ℕ) (i : ι) :
    toExponent u i = u i := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply u) i

noncomputable def storageEmbedding (α : Type) [Finite α] :
    Storage →+ Exponents (Option Turing.PartrecToTM2.K' ⊕ α) where
  toFun p := toExponent (Sum.elim (splitPoint p.1 p.2) (fun _ => 0))
  map_zero' := by ext i; rcases i with (_|i)|i <;> simp [toExponent_apply,splitPoint]
  map_add' p q := by ext i; rcases i with (_|i)|i <;> simp [toExponent_apply,splitPoint]

lemma storageEmbedding_injective (α : Type) [Finite α] : Function.Injective (storageEmbedding α) := by
  intro p q hh
  have H (i : Option Turing.PartrecToTM2.K' ⊕ α) := DFunLike.congr_fun hh i
  apply Prod.ext
  · simpa [storageEmbedding,toExponent_apply,splitPoint] using H (.inl none)
  · funext i
    simpa [storageEmbedding,toExponent_apply,splitPoint] using H (.inl (some i))

-- Each linear component of the transition relation supplies one pair of affine maps.
lemma representSemiGraph (G : Set (Storage × Storage)) (hs : IsSemilinearSet G) :
    ∃ (ι ε : Type) (_ : Fintype ι) (_ : Fintype ε) (L R : ε → AffineAction ι)
      (f : Storage →+ Exponents ι), Function.Injective f ∧
        ∀ x y, Adjacent L R x y ↔ ∃ p q, (p,q) ∈ G ∧ f p = x ∧ f q = y := by
  classical
  obtain ⟨S, hlin, hG⟩ := isSemilinearSet_iff.mp hs
  let E := (↑S : Type)
  choose a n g hg using fun e : E => isLinearSet_iff_exists_fin_addMonoidHom.mp (hlin e.val e.property)
  let A := Σ e : E, Fin (n e)
  let I := Option Turing.PartrecToTM2.K' ⊕ A
  let f := storageEmbedding A
  let par (e : E) : Exponents I →+ (Fin (n e) → ℕ) :=
    ⟨⟨fun u j => u (.inr ⟨e,j⟩),rfl⟩,fun _ _ => rfl⟩
  let action (e : E) (proj : Storage × Storage →+ Storage) : AffineAction I :=
    ⟨f (proj (a e)), f.comp (proj.comp ((g e).comp (par e)))⟩
  let fst := AddMonoidHom.fst Storage Storage
  let snd := AddMonoidHom.snd Storage Storage
  refine ⟨I,E,inferInstance,inferInstance,fun e => action e fst,fun e => action e snd,
    f,storageEmbedding_injective A,?_⟩
  have hm (e : E) (p : Storage × Storage →+ Storage) (u : Exponents I) :
      move (action e p) u = f (p (a e + g e (par e u))) := by
    change f (p (g e (par e u))) + f (p (a e)) = _
    rw [map_add,map_add,add_comm]
  intro x y
  constructor
  · rintro ⟨⟨e,u⟩,rfl,rfl⟩
    let pp := a e + g e (par e u)
    refine ⟨pp.1,pp.2,?_,(hm e fst u).symm,(hm e snd u).symm⟩
    rw [hG]
    refine ⟨e.val,e.property,?_⟩
    rw [hg e]
    exact ⟨_,⟨par e u,rfl⟩,rfl⟩
  · rintro ⟨p,q,hpq,rfl,rfl⟩
    rw [hG] at hpq
    obtain ⟨e,he,hpq⟩ := hpq
    let z : E := ⟨e,he⟩
    change (p,q) ∈ z.val at hpq
    rw [hg z] at hpq
    obtain ⟨_,⟨v,rfl⟩,hv⟩ := hpq
    let incl : Fin (n z) → I := fun j => .inr ⟨z,j⟩
    have hinj : Function.Injective incl := by
      intro i j h
      exact Sigma.mk.inj_iff.mp (Sum.inr.inj h) |>.2 |> eq_of_heq
    let u : Exponents I := toExponent (Function.extend incl v 0)
    have hu : par z u = v := by
      funext i
      exact (toExponent_apply _ _).trans (hinj.extend_apply _ _ _)
    change a z + g z v = (p,q) at hv
    refine ⟨(z,u),?_,?_⟩
    · change move (action z fst) u = _
      rw [hm,hu,hv]; rfl
    · change move (action z snd) u = _
      rw [hm,hu,hv]; rfl

lemma model_connected {ι ε : Type} (G : Set (Storage × Storage)) (L R : ε → AffineAction ι)
    (f : Storage →+ Exponents ι) (hf : Function.Injective f)
    (he : ∀ x y, Adjacent L R x y ↔ ∃ p q, (p,q) ∈ G ∧ f p = x ∧ f q = y)
    (p q : Storage) :
    Relation.EqvGen (Adjacent L R) (f p) (f q) ↔ Relation.EqvGen (fun x y => (x,y) ∈ G) p q := by
  constructor
  · let cls (x : Exponents ι) := ∃ y, f y = x ∧ Relation.EqvGen (fun a b => (a,b) ∈ G) p y
    have hh {x y : Exponents ι} (h : Relation.EqvGen (Adjacent L R) x y) : cls x ↔ cls y := by
      induction h with
      | rel x y h =>
        obtain ⟨a,b,hab,rfl,rfl⟩ := (he _ _).mp h
        have hrel : Relation.EqvGen (fun a b => (a,b) ∈ G) a b := .rel _ _ hab
        constructor
        · rintro ⟨u,hu,hu'⟩
          obtain rfl := hf hu
          exact ⟨b,rfl,.trans _ _ _ hu' hrel⟩
        · rintro ⟨u,hu,hu'⟩
          obtain rfl := hf hu
          exact ⟨a,rfl,.trans _ _ _ hu' (.symm _ _ hrel)⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ik => exact ih.trans ik
    intro h
    obtain ⟨u,hu,hr⟩ := (hh h).mp ⟨_,rfl,.refl _⟩
    exact hf hu ▸ hr
  · intro h
    induction h with
    | rel x y h => exact .rel _ _ ((he _ _).mpr ⟨x,y,h,rfl,rfl⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik


lemma affineHalting :
    ∃ (ι ε : Type) (_ : Fintype ι) (_ : Fintype ε) (L R : ε → AffineAction ι) (v w b : Exponents ι)
      (g : Nat.Partrec.Code → ℕ), Computable g ∧ ∀ c,
        Relation.EqvGen (Adjacent L R) (v+g c • b) w ↔ (c.eval 0).Dom := by
  classical
  obtain ⟨code, hcode⟩ := universalMachine
  obtain ⟨S,hs,hstart⟩ := StackEncoding.supportFor code
  let G := StackEncoding.configEdges Turing.PartrecToTM2.tr S
  obtain ⟨ι,ε,iF,eF,L,R,f,hf,he⟩ := representSemiGraph G (StackEncoding.configEdges_semi _ _)
  let t := Turing.PartrecToTM2.halt [0]
  let initial := Turing.PartrecToTM2.init code
  let startTag := StackEncoding.ctrlTag S (some (Turing.PartrecToTM2.trNormal code .halt)) none
  let p : Storage := (startTag,0)
  let dir : Storage := (0,Pi.single Turing.PartrecToTM2.K'.main 1)
  let g (c : Nat.Partrec.Code) := StackEncoding.inputNumber (Encodable.encode c)
  have hinit (c : Nat.Partrec.Code) :
      StackEncoding.configPoint S (initial [Encodable.encode c]) = p + g c • dir := by
    apply Prod.ext
    · simp [StackEncoding.configPoint,initial,Turing.PartrecToTM2.init,p,dir,startTag]
    · funext i
      cases i <;> simp [StackEncoding.configPoint,StackEncoding.encodeStacks,initial,
        Turing.PartrecToTM2.init,Turing.PartrecToTM2.K'.elim,dir,p,g,StackEncoding.inputNumber,StackEncoding.pack]
  refine ⟨ι,ε,iF,eF,L,R,f p,f (StackEncoding.configPoint S t),f dir,g,
    (StackEncoding.inputNumber_primrec.comp Primrec.encode).to_comp,fun c => ?_⟩
  rw [← map_nsmul, ← map_add, ← hinit]
  exact (model_connected G L R f hf he _ _).trans ((StackEncoding.configConnectivity (ihab := ⟨Turing.PartrecToTM2.trNormal code .halt⟩) _ _ hs _ t
    (by change some _ ∈ Finset.insertNone S; simpa using hstart) rfl).trans (hcode c))


end OMA.Mo21120

open OMA.S_mo_21120 OMA.Mo21120 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_21120.main) := by
  rintro ⟨a, ha, hc⟩
  apply ComputablePred.halting_problem 0
  suffices hh : ∃ f : Nat.Partrec.Code → System, Computable (fun c => Encodable.encode (f c)) ∧
      ∀ c, HasCertificate (f c) ↔ (c.eval 0).Dom by
    obtain ⟨f, hf, he⟩ := hh
    apply ComputablePred.computable_iff.mpr
    refine ⟨_, ha.comp hf, funext fun c => propext ?_⟩
    exact ((hc (f c)).trans (he c)).symm
  classical
  obtain ⟨ι,ε,iF,eF,L,R,v,w,b,g,hg,he⟩ := affineHalting
  obtain ⟨f,hf,hS⟩ := graphFamily L R v w b
  exact ⟨fun c => f (g c),hf.comp hg,fun c => (hS (g c)).trans (he c)⟩
