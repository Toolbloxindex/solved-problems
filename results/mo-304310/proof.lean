import OMAStatements.S_mo_304310

open scoped BigOperators

private theorem tpBinomCount (n : ℕ) :
    ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, i.1.centralBinom*i.2.centralBinom = 4^n := by
  let c := Nat.centralBinom
  change ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, c i.1*c i.2 = 4^n
  induction n with
  | zero => simp [c, Nat.centralBinom]
  | succ n ih =>
    apply Nat.eq_of_mul_eq_mul_left (show 0<n+1 by omega)
    rw [pow_succ,← ih, Finset.mul_sum]
    have hsplit (m : ℕ) :
        ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, (i.1+i.2)*(c i.1*c i.2) =
        2*∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, i.1*(c i.1*c i.2) := by
      simp only [add_mul,Finset.sum_add_distrib,two_mul]
      congr 1
      rw [← Finset.Nat.sum_antidiagonal_swap (f := fun i : ℕ×ℕ => i.1*(c i.1*c i.2))]
      exact Finset.sum_congr rfl fun i _ => by simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (c i.1)]
    calc
      _ = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal (n+1), (i.1+i.2)*(c i.1*c i.2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hi]
      _ = 2*∑ i ∈ Finset.HasAntidiagonal.antidiagonal (n+1), i.1*(c i.1*c i.2) := hsplit _
      _ = 4*∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, (2*i.1+1)*(c i.1*c i.2) := by
        rw [Finset.Nat.sum_antidiagonal_succ]
        simp only [Nat.zero_mul, zero_add, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        change 2*((i.1+1)*(c (i.1+1)*c i.2))=4*((2*i.1+1)*(c i.1*c i.2))
        rw [← mul_assoc (i.1+1), Nat.succ_mul_centralBinom_succ]
        ring
      _ = (n+1)*(∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, c i.1*c i.2)*4 := by
        rw [show (∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, (2*i.1+1)*(c i.1*c i.2)) =
            (n+1)*∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, c i.1*c i.2 by
          simp only [add_mul, Finset.sum_add_distrib, one_mul, mul_assoc, ← Finset.mul_sum]
          rw [← hsplit]
          have hh : ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, (i.1+i.2)*(c i.1*c i.2) =
            n*∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, c i.1*c i.2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i hi => by rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hi]
          rw [hh] <;> ring]
        ring
      _ = _ := by ring

open OMA.S_mo_304310

section
variable {A : Type*} [Ring A] [StarRing A]

private theorem transProjection_star_mul_zero (hA : IsBaerStarRing A) {a : A}
    (h : star a * a = 0) : a = 0 := by
  obtain ⟨e, he, hann⟩ := hA ({star a} : Set A)
  have hea : e * a = a := (hann a).mp (by simpa using h)
  have hse : star a * e = 0 := by simpa using (hann e).mpr he.isIdempotentElem.eq
  have hh := congrArg star hse
  simpa [star_mul, he.isSelfAdjoint.star_eq, hea] using hh

private theorem transProjection_left (hA : IsBaerStarRing A) (y : A) :
    IsStarProjection (leftProjection hA y) ∧
      ∀ a : A, (a * y = 0 ↔ a * leftProjection hA y = 0) := by
  let e := Classical.choose (hA ({star y} : Set A))
  have he : IsStarProjection e ∧
      ∀ a : A, ((∀ s ∈ ({star y} : Set A), s * a = 0) ↔ e * a = a) :=
    Classical.choose_spec (hA ({star y} : Set A))
  change IsStarProjection (1 - e) ∧ _
  refine ⟨he.1.one_sub, ?_⟩
  intro a
  change a * y = 0 ↔ a * (1 - e) = 0
  have hh : star y * star a = 0 ↔ e * star a = star a := by
    simpa using he.2 (star a)
  constructor
  · intro h
    have hs : star y * star a = 0 := by simpa [star_mul] using congrArg star h
    have ht : a * e = a := by
      simpa [star_mul, he.1.isSelfAdjoint.star_eq] using congrArg star (hh.mp hs)
    simp [mul_sub, ht]
  · intro h
    have ht : a * e = a := (sub_eq_zero.mp (by simpa [mul_sub] using h : a - a * e = 0)).symm
    have hs : e * star a = star a := by
      simpa [star_mul, he.1.isSelfAdjoint.star_eq] using congrArg star ht
    simpa [star_mul] using congrArg star (hh.mpr hs)

private theorem transProjection_fixed (hA : IsBaerStarRing A) (y : A) :
    leftProjection hA y * y = y := by
  obtain ⟨hq, hann⟩ := transProjection_left hA y
  have h : (1 - leftProjection hA y) * y = 0 :=
    (hann _).mpr (by simp [sub_mul, hq.isIdempotentElem.eq])
  exact (sub_eq_zero.mp (by simpa [sub_mul] using h : y - leftProjection hA y * y = 0)).symm

private theorem transProjection_mono {p r : A} (hp : IsFiniteProjection p)
    (hr : IsStarProjection r) (hpr : p * r = r) : IsFiniteProjection r := by
  have hrp : r * p = r := by
    simpa [star_mul, hp.1.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq]
      using congrArg star hpr
  refine ⟨hr, ?_⟩
  intro a ha
  obtain ⟨hacar, haa⟩ := ha
  have hra : r * a = a := by
    calc
      r * a = r * (r * a * r) := congrArg (r * ·) hacar.symm
      _ = a := by rw [← mul_assoc, ← mul_assoc, hr.isIdempotentElem.eq, hacar]
  have har : a * r = a := by
    calc
      a * r = r * a * r * r := congrArg (· * r) hacar.symm
      _ = a := by rw [mul_assoc (r * a), hr.isIdempotentElem.eq, hacar]
  have hpa : p * a = a := by calc
    p * a = p * (r * a) := congrArg (p * ·) hra.symm
    _ = a := by rw [← mul_assoc, hpr, hra]
  have hap : a * p = a := by calc
    a * p = a * r * p := congrArg (· * p) har.symm
    _ = a := by rw [mul_assoc, hrp, har]
  have hrs : r * star a = star a := by
    simpa [star_mul, hr.isSelfAdjoint.star_eq] using congrArg star har
  have hsr : star a * r = star a := by
    simpa [star_mul, hr.isSelfAdjoint.star_eq] using congrArg star hra
  have hps : p * star a = star a := by
    simpa [star_mul, hp.1.isSelfAdjoint.star_eq] using congrArg star hap
  have hsp : star a * p = star a := by
    simpa [star_mul, hp.1.isSelfAdjoint.star_eq] using congrArg star hpa
  have hc : (p - r) * (p - r) = p - r := by
    rw [sub_mul, mul_sub, mul_sub, hp.1.isIdempotentElem.eq,
      hr.isIdempotentElem.eq, hpr, hrp, sub_self, sub_zero]
  have hb : p * (a + (p - r)) * p = a + (p - r) := by
    simp [mul_add, add_mul, mul_sub, sub_mul, hpa, hap, hpr, hrp, hp.1.isIdempotentElem.eq]
  have hsa : star (a + (p - r)) = star a + (p - r) := by
    simp [hp.1.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq]
  have hax : a * (p - r) = 0 := by rw [mul_sub, hap, har, sub_self]
  have hxs : (p - r) * star a = 0 := by rw [sub_mul, hps, hrs, sub_self]
  have hsx : star a * (p - r) = 0 := by rw [mul_sub, hsp, hsr, sub_self]
  have hxa : (p - r) * a = 0 := by rw [sub_mul, hpa, hra, sub_self]
  have hbs : (a + (p - r)) * star (a + (p - r)) = p := by
    rw [hsa, add_mul, mul_add a, mul_add (p - r), haa, hc, hax, hxs, add_zero, zero_add]
    abel
  have h := hp.2 (a + (p - r)) ⟨hb, hbs⟩
  rw [hsa, add_mul, mul_add (star a), mul_add (p - r), hc, hsx, hxa, add_zero, zero_add] at h
  have ht : star a * a + (p - r) = r + (p - r) := h.trans (by abel)
  exact add_right_cancel ht

private theorem transProjection_family (hA : IsBaerStarRing A) {ι : Type*}
    (f : ι → A) :
    ∃ g : A, IsStarProjection g ∧ ∀ a : A, (a * g = 0 ↔ ∀ i, a * f i = 0) := by
  obtain ⟨e, he, hann⟩ := hA (Set.range fun i => star (f i))
  refine ⟨1 - e, he.one_sub, ?_⟩
  intro a
  have hh : (∀ i, star (f i) * star a = 0) ↔ e * star a = star a := by
    simpa only [Set.forall_mem_range] using hann (star a)
  have heq : a * e = a ↔ e * star a = star a := by
    constructor <;> intro H
    · simpa only [star_mul, he.isSelfAdjoint.star_eq] using congrArg star H
    · simpa only [star_mul, he.isSelfAdjoint.star_eq, star_star] using congrArg star H
  rw [mul_sub, mul_one, sub_eq_zero, eq_comm (a := a), heq, ← hh]
  constructor <;> intro H i
  · simpa only [star_mul, star_star, star_zero] using congrArg star (H i)
  · simpa only [star_mul, star_zero] using congrArg star (H i)

private theorem transProjection_familyFixed {ι : Type*} {f : ι → A} {g : A}
    (hg : IsStarProjection g)
    (hg' : ∀ a : A, (a * g = 0 ↔ ∀ i, a * f i = 0)) (i : ι) :
    g * f i = f i := by
  have h := (hg' (1 - g)).mp
    (by rw [sub_mul, one_mul, hg.isIdempotentElem.eq, sub_self]) i
  exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h)).symm

private theorem transProjection_monoFixed {r p : A} (hr : IsStarProjection r)
    (hp : IsStarProjection p) (h : p * r = r) : r * p = r := by
  simpa only [star_mul, hr.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
    using congrArg star h

private theorem transProjection_supportIsometry (hA : IsBaerStarRing A) {r s v : A}
    (hr : IsStarProjection r) (_hs : IsStarProjection s)
    (hvr : star v * v = r) (hvs : v * star v = s) :
    v * r = v ∧ s * v = v := by
  have hh : v * (1 - r) = 0 := by
    apply transProjection_star_mul_zero hA
    simp only [star_mul, star_sub, star_one, hr.isSelfAdjoint.star_eq]
    calc
      _ = (1 - r) * (star v * v) * (1 - r) := by noncomm_ring
      _ = 0 := by rw [hvr, sub_mul, one_mul, hr.isIdempotentElem.eq, sub_self, zero_mul]
  have hv : v * r = v :=
    (sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hh : v - v * r = 0)).symm
  exact ⟨hv, by rw [← hvs, mul_assoc, hvr, hv]⟩

private theorem transProjection_assemble (hA : IsBaerStarRing A) {ι : Type*}
    {r s : A} (hr : IsStarProjection r) (hs : IsStarProjection s)
    (u v w : ι → A)
    (hu : ∀ i, IsStarProjection (u i)) (hv : ∀ i, IsStarProjection (v i))
    (hr' : ∀ a : A, (a * r = 0 ↔ ∀ i, a * u i = 0))
    (hs' : ∀ a : A, (a * s = 0 ↔ ∀ i, a * v i = 0))
    (hor : ∀ i j, u i * v j = 0)
    (hoo : ∀ i j, i ≠ j → u i * u j = 0 ∧ v i * v j = 0)
    (hw : ∀ i, star (w i) * w i = u i ∧ w i * star (w i) = v i) :
    ∃ W : A, star W * W = r ∧ W * star W = s := by
  have hvw (i : ι) : v i * w i = w i :=
    (transProjection_supportIsometry hA (hu i) (hv i) (hw i).1 (hw i).2).2
  obtain ⟨g, hg, hg'⟩ := transProjection_family hA (fun i => u i + w i)
  let j := g + g - 1
  have hj : star j = j := by simp only [j, star_sub, star_add, star_one, hg.isSelfAdjoint.star_eq]
  have hjj : j * j = 1 := by
    calc
      _ = g * g + g * g + g * g + g * g - g - g - g - g + 1 := by
        dsimp [j]; noncomm_ring
      _ = 1 := by rw [hg.isIdempotentElem.eq]; abel
  have hgv (i : ι) : g * (u i - w i) = 0 := by
    have hh : star (u i - w i) * g = 0 := by
      apply (hg' _).mpr
      intro k
      have h₁ : u i * w k = 0 := by
        rw [← hvw k, ← mul_assoc, hor, zero_mul]
      have h₂ : star (w i) * u k = 0 := by
        simpa only [star_mul, (hu k).isSelfAdjoint.star_eq, star_zero] using
          congrArg star (show u k * w i = 0 by rw [← hvw i, ← mul_assoc, hor, zero_mul])
      rw [star_sub, (hu i).isSelfAdjoint.star_eq, sub_mul, mul_add, mul_add,
        h₁, h₂, add_zero, zero_add]
      by_cases h : i = k
      · subst k
        rw [(hu i).isIdempotentElem.eq, (hw i).1, sub_self]
      · have hk : star (w i) * w k = 0 := by
          calc
            _ = star (v i * w i) * (v k * w k) := by rw [hvw, hvw]
            _ = star (w i) * (v i * v k) * w k := by
              rw [star_mul, (hv i).isSelfAdjoint.star_eq]
              noncomm_ring
            _ = 0 := by rw [(hoo i k h).2, mul_zero, zero_mul]
        rw [(hoo i k h).1, hk, sub_self]
    simpa only [star_mul, hg.isSelfAdjoint.star_eq, star_star, star_zero] using congrArg star hh
  have hju (i : ι) : j * u i = w i := by
    have h₁ := transProjection_familyFixed hg hg' i
    have h₂ : g * u i = g * w i := sub_eq_zero.mp (by simpa only [mul_sub] using hgv i)
    simp only [mul_add] at h₁
    dsimp [j]
    rw [← h₂] at h₁
    rw [sub_mul, add_mul, one_mul, h₁]
    abel
  have hjw (i : ι) : j * w i = u i := by rw [← hju, ← mul_assoc, hjj, one_mul]
  have hjrv (i : ι) : j * r * j * v i = v i := by
    rw [mul_assoc (j * r), show j * v i = u i * star (w i) by
      rw [← (hw i).2, ← mul_assoc, hjw], ← mul_assoc (j * r),
      mul_assoc j, transProjection_familyFixed hr hr', hju, (hw i).2]
  have hsr : (j * r * j - s) * s = j * r * j - s := by
    have hl : (1 - s) * j * r = 0 := by
      apply (hr' _).mpr
      intro i
      rw [mul_assoc, hju, sub_mul, one_mul]
      have hh : s * w i = w i := by
        calc
          s * w i = s * (v i * w i) := congrArg (s * ·) (hvw i).symm
          _ = w i := by rw [← mul_assoc, transProjection_familyFixed hs hs', hvw]
      rw [hh, sub_self]
    have hls : (j * r * j) * (1 - s) = 0 := by
      have hzero : (1 - s) * j * r * j = 0 := by rw [hl, zero_mul]
      simpa only [star_mul, hj, hr.isSelfAdjoint.star_eq, star_sub, star_one,
        hs.isSelfAdjoint.star_eq, star_zero, mul_assoc] using congrArg star hzero
    have hfix : (j * r * j) * s = j * r * j :=
      (sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hls)).symm
    rw [sub_mul, hfix, hs.isIdempotentElem.eq]
  have hjs : j * r * j = s := by
    apply sub_eq_zero.mp
    rw [← hsr]
    apply (hs' _).mpr
    intro i
    rw [sub_mul, hjrv, transProjection_familyFixed hs hs', sub_self]
  refine ⟨j * r, ?_, ?_⟩
  · rw [star_mul, hj, hr.isSelfAdjoint.star_eq]
    calc
      _ = r * (j * j) * r := by noncomm_ring
      _ = r := by rw [hjj, mul_one, hr.isIdempotentElem.eq]
  · rw [star_mul, hj, hr.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc j r r,
      hr.isIdempotentElem.eq, hjs]

private theorem transProjection_noFrame (hA : IsBaerStarRing A) {p : A}
    (hp : IsFiniteProjection p) (e : ℕ → A)
    (he : ∀ i, IsStarProjection (e i))
    (hpe : ∀ i, p * e i = e i)
    (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (hw : ∀ i j, ∃ w : A, star w * w = e i ∧ w * star w = e j) :
    e 0 = 0 := by
  classical
  let f (i : ℕ) := e (2 * i)
  let g (i : ℕ) := e (2 * i + 1)
  let t (i : ℕ) := e (2 * i + 2)
  obtain ⟨r, hr, hrf⟩ := transProjection_family hA f
  obtain ⟨s, hs, hsg⟩ := transProjection_family hA g
  obtain ⟨d, hd, hdt⟩ := transProjection_family hA t
  choose u hu using fun i : ℕ => hw (2 * i) (2 * i + 1)
  choose v hv using fun i : ℕ => hw (2 * i + 1) (2 * i + 2)
  obtain ⟨U, hUr, hUs⟩ := transProjection_assemble hA hr hs f g u
    (fun _ => he _) (fun _ => he _) hrf hsg
    (fun i j => ho _ _ (by omega))
    (fun i j hij => ⟨ho _ _ (by omega), ho _ _ (by omega)⟩) hu
  obtain ⟨V, hVs, hVd⟩ := transProjection_assemble hA hs hd g t v
    (fun _ => he _) (fun _ => he _) hsg hdt
    (fun i j => ho _ _ (by omega))
    (fun i j hij => ⟨ho _ _ (by omega), ho _ _ (by omega)⟩) hv
  have hpr : p * r = r := by
    have hh : (1 - p) * r = 0 := (hrf _).mpr (by
      intro i
      rw [sub_mul, one_mul, show p * f i = f i from hpe _, sub_self])
    exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hh)).symm
  have hrd : r * d = d := by
    have hh : (1 - r) * d = 0 := (hdt _).mpr (by
      intro i
      have hh := transProjection_familyFixed hr hrf (i + 1)
      change r * e (2 * (i + 1)) = e (2 * (i + 1)) at hh
      rw [show t i = e (2 * (i + 1)) by dsimp [t]; congr 1,
        sub_mul, one_mul, hh, sub_self])
    exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hh)).symm
  have hdu : d * e 0 = 0 := by
    have h : e 0 * d = 0 := (hdt _).mpr (fun i => ho _ _ (by omega))
    simpa only [star_mul, hd.isSelfAdjoint.star_eq, (he 0).isSelfAdjoint.star_eq,
      star_zero] using congrArg star h
  let W := V * U
  have hUr' := transProjection_supportIsometry hA hr hs hUr hUs
  have hVs' := transProjection_supportIsometry hA hs hd hVs hVd
  have hWr : star W * W = r := by
    calc
      _ = star U * (star V * V) * U := by dsimp [W]; rw [star_mul]; noncomm_ring
      _ = r := by rw [hVs, mul_assoc, hUr'.2, hUr]
  have hWd : W * star W = d := by
    calc
      _ = V * (U * star U) * star V := by dsimp [W]; rw [star_mul]; noncomm_ring
      _ = d := by rw [hUs, hVs'.1, hVd]
  have hW := transProjection_supportIsometry hA hr hd hWr hWd
  have hl : r * W = W := by
    calc
      r * W = r * (d * W) := congrArg (r * ·) hW.2.symm
      _ = W := by rw [← mul_assoc, hrd, hW.2]
  have hL : r * star W = star W := by
    simpa only [star_mul, hr.isSelfAdjoint.star_eq] using congrArg star hW.1
  have hR : star W * r = star W := by
    simpa only [star_mul, hr.isSelfAdjoint.star_eq] using congrArg star hl
  have h := (transProjection_mono hp hr hpr).2 (star W) ⟨by rw [hL, hR], by
    rw [star_star, hWr]⟩
  have hdr : d = r := by simpa only [star_star, hWd] using h
  calc
    e 0 = r * e 0 := (transProjection_familyFixed hr hrf 0).symm
    _ = 0 := by rw [← hdr, hdu]

private theorem transProjection_fixStar {a g : A} (hg : IsStarProjection g)
    (h : g * a = a) : star a * g = star a := by
  simpa only [star_mul, hg.isSelfAdjoint.star_eq] using congrArg star h

private theorem transProjection_left_le (hA : IsBaerStarRing A) {g x : A}
    (h : g * x = x) : g * leftProjection hA x = leftProjection hA x := by
  have hh := (transProjection_left hA x).2 (1 - g) |>.mp
    (by rw [sub_mul, one_mul, h, sub_self])
  exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hh)).symm

private theorem transProjection_equalGramSupports (hA : IsBaerStarRing A)
    {c d : A} (h : star c * c = star d * d) (ho : star c * d = star d * c) :
    ∃ w : A, star w * w = leftProjection hA c ∧ w * star w = leftProjection hA d := by
  let g := leftProjection hA (c + d)
  let e := leftProjection hA c
  let f := leftProjection hA d
  let j := g + g - 1
  have hg : IsStarProjection g := (transProjection_left hA (c + d)).1
  have he : IsStarProjection e := (transProjection_left hA c).1
  have hf : IsStarProjection f := (transProjection_left hA d).1
  have hj : star j = j := by simp only [j, star_sub, star_add, star_one, hg.isSelfAdjoint.star_eq]
  have hjj : j * j = 1 := by
    calc
      _ = g * g + g * g + g * g + g * g - g - g - g - g + 1 := by
        dsimp [j]; noncomm_ring
      _ = 1 := by rw [hg.isIdempotentElem.eq]; abel
  have hz : star (c - d) * g = 0 := (transProjection_left hA (c + d)).2 _ |>.mp (by
    simp only [star_sub, sub_mul, mul_add, ho, h]
    abel)
  have heq : g * c = g * d := by
    apply sub_eq_zero.mp
    have hh := congrArg star hz
    simpa only [g, star_mul, hg.isSelfAdjoint.star_eq, star_star, star_zero, mul_sub] using hh
  have hjc : j * c = d := by
    have hgfix := transProjection_fixed hA (c + d)
    change g * (c + d) = c + d at hgfix
    rw [mul_add, ← heq] at hgfix
    simp only [j, sub_mul, add_mul, one_mul, hgfix]
    abel
  have hjd : j * d = c := by rw [← hjc, ← mul_assoc, hjj, one_mul]
  have hje : (j * e * j) * d = d := by
    rw [mul_assoc (j * e), hjd, mul_assoc j, transProjection_fixed hA c, hjc]
  have hlef : (j * e * j) * f = f := transProjection_left_le hA hje
  have hjf : (j * f * j) * c = c := by
    rw [mul_assoc (j * f), hjc, mul_assoc j, transProjection_fixed hA d, hjd]
  have hlf : (j * f * j) * e = e := transProjection_left_le hA hjf
  have hright : f * (j * e * j) = j * e * j := by
    calc
      _ = j * ((j * f * j) * e) * j := by
        simp only [← mul_assoc, hjj, one_mul]
      _ = _ := by rw [hlf]
  have hs : star (j * e * j) = j * e * j := by
    simp only [star_mul, hj, he.isSelfAdjoint.star_eq, mul_assoc]
  have hleft : (j * e * j) * f = j * e * j := by
    simpa only [star_mul, hf.isSelfAdjoint.star_eq, hs] using congrArg star hright
  refine ⟨j * e, ?_, ?_⟩
  · rw [star_mul, hj, he.isSelfAdjoint.star_eq]
    calc
      _ = e * (j * j) * e := by noncomm_ring
      _ = e := by rw [hjj, mul_one, he.isIdempotentElem.eq]
  · rw [star_mul, hj, he.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc j e e,
      he.isIdempotentElem.eq]
    exact hleft.symm.trans hlef

private theorem transProjection_noCommonGram (hA : IsBaerStarRing A)
    {p : A} (hp : IsFiniteProjection p) (c : ℕ → A)
    (hpc : ∀ i, p * c i = c i)
    (heq : ∀ i j, star (c i) * c i = star (c j) * c j)
    (ho : ∀ i j, i ≠ j → star (c i) * c j = 0) : c 0 = 0 := by
  let e (i : ℕ) := leftProjection hA (c i)
  have he (i : ℕ) : IsStarProjection (e i) := (transProjection_left hA (c i)).1
  have horth i j (hn : i ≠ j) : e i * e j = 0 := by
    have h₁ : star (c i) * e j = 0 := (transProjection_left hA (c j)).2 _ |>.mp (ho i j hn)
    have h₂ : e j * c i = 0 := by
      simpa only [star_mul, (he j).isSelfAdjoint.star_eq, star_star, star_zero]
        using congrArg star h₁
    have h₃ : e j * e i = 0 := (transProjection_left hA (c i)).2 _ |>.mp h₂
    simpa only [star_mul, (he i).isSelfAdjoint.star_eq, (he j).isSelfAdjoint.star_eq, star_zero]
      using congrArg star h₃
  have hw i j : ∃ w : A, star w * w = e i ∧ w * star w = e j := by
    by_cases hij : i = j
    · subst j
      exact ⟨e i, by simp only [(he i).isSelfAdjoint.star_eq, (he i).isIdempotentElem.eq],
        by simp only [(he i).isSelfAdjoint.star_eq, (he i).isIdempotentElem.eq]⟩
    · exact transProjection_equalGramSupports hA (heq i j) ((ho i j hij).trans (ho j i (fun h => hij h.symm)).symm)
  have hz := transProjection_noFrame hA hp e he (fun i => transProjection_left_le hA (hpc i))
    horth hw
  have hfix : e 0 * c 0 = c 0 := transProjection_fixed hA (c 0)
  rw [hz, zero_mul] at hfix
  exact hfix.symm

private theorem transProjection_starFix {a g : A} (hg : IsStarProjection g)
    (h : a * g = a) : g * star a = star a := by
  simpa only [star_mul, hg.isSelfAdjoint.star_eq] using congrArg star h

private theorem transProjection_cornerSides {a q : A} (hq : IsStarProjection q)
    (h : q * a * q = a) : q * a = a ∧ a * q = a := by
  constructor
  · calc
      q * a = q * (q * a * q) := congrArg (q * ·) h.symm
      _ = a := by rw [← mul_assoc, ← mul_assoc, hq.isIdempotentElem.eq, h]
  · calc
      a * q = q * a * q * q := congrArg (· * q) h.symm
      _ = a := by rw [mul_assoc (q * a), hq.isIdempotentElem.eq, h]

private def transProjection_columns {A : Type*} [Ring A] [StarRing A] (q a : A) :
    ℕ → A := Nat.rec (q - star a * a) (fun _ z => star a * z)

private theorem transProjection_columns_spec {q a : A} (hq : IsStarProjection q)
    (hcorner : q * a * q = a) (haa : a * star a = q) :
    let b := transProjection_columns q a
    let e := q - star a * a
    IsStarProjection e ∧ (∀ i, q * b i = b i ∧ b i * e = b i) ∧
    (∀ i, star (b i) * b i = e) ∧ (∀ i j, i ≠ j → star (b i) * b j = 0) := by
  dsimp only
  let e := q - star a * a
  let b := transProjection_columns q a
  obtain ⟨hqa, haq⟩ := transProjection_cornerSides hq hcorner
  have hqs := transProjection_starFix hq haq
  have hz : a * e = 0 := by
    rw [show e = q - star a * a from rfl, mul_sub, haq, ← mul_assoc, haa, hqa, sub_self]
  have hs : star e = e := by
    simp only [e, star_sub, star_mul, star_star, hq.isSelfAdjoint.star_eq]
  have hs' : e * star a = 0 := by
    simpa only [star_mul, hs, star_zero] using congrArg star hz
  have hqe : q * e = e := by
    rw [show e = q - star a * a from rfl, mul_sub, hq.isIdempotentElem.eq, ← mul_assoc, hqs]
  have heq : e * q = e := by
    simpa only [star_mul, hs, hq.isSelfAdjoint.star_eq] using congrArg star hqe
  have hee : e * e = e := by
    calc
      e * e = e * q - (e * star a) * a := by
        conv_lhs => rhs; change q - star a * a
        rw [mul_sub, ← mul_assoc]
      _ = e := by rw [heq, hs', zero_mul, sub_zero]
  have he : IsStarProjection e := ⟨hee, hs⟩
  have hb₀ : b 0 = e := rfl
  have hb₁ (i : ℕ) : b (i + 1) = star a * b i := rfl
  have hb (i : ℕ) : q * b i = b i ∧ b i * e = b i := by
    induction i with
    | zero => rw [hb₀]; exact ⟨hqe, hee⟩
    | succ i ih => rw [hb₁]; exact
        ⟨by rw [← mul_assoc, hqs], by rw [mul_assoc, ih.2]⟩
  have gram_succ (i j : ℕ) : star (b (i + 1)) * b (j + 1) = star (b i) * b j := by
    rw [hb₁, hb₁, star_mul, star_star]
    calc
      _ = star (b i) * ((a * star a) * b j) := by noncomm_ring
      _ = _ := by rw [haa, (hb j).1]
  have hgram (i : ℕ) : star (b i) * b i = e := by
    induction i with
    | zero => rw [hb₀, hs, hee]
    | succ i ih => exact (gram_succ i i).trans ih
  have horth (i j : ℕ) : i ≠ j → star (b i) * b j = 0 := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact fun h => (h rfl).elim
      | succ j => intro _; rw [hb₀, hb₁, hs, ← mul_assoc, hs', zero_mul]
    | succ i ih =>
      cases j with
      | zero => intro _; rw [hb₀, hb₁, star_mul, star_star, mul_assoc, hz, mul_zero]
      | succ j => intro h; rw [gram_succ, ih j (by omega)]
  exact ⟨he, hb, hgram, horth⟩

private theorem transProjection_pullback_nonzero {hA : IsBaerStarRing A} {b y : A}
    (hfix : leftProjection hA y * b = b) (h : b ≠ 0) : star y * b ≠ 0 := by
  intro hz
  apply h
  have hs := transProjection_fixStar (transProjection_left hA y).1 hfix
  have hh : star b * y = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hz
  have ht := (transProjection_left hA y).2 (star b) |>.mp hh
  rw [hs] at ht
  simpa only [star_star, star_zero] using congrArg star ht

private theorem transProjection_weightGram {q a y : A}
    (hq : IsStarProjection q) (hcorner : q * a * q = a) (haa : a * star a = q)
    (hcomm : Commute (y * star y) (star a))
    (hcommE : Commute (y * star y) (q - star a * a)) :
    let c (i : ℕ) := star y * transProjection_columns q a i
    (∀ i j, star (c i) * c i = star (c j) * c j) ∧
    (∀ i j, i ≠ j → star (c i) * c j = 0) := by
  dsimp only
  let b := transProjection_columns q a
  let g := y * star y
  obtain ⟨_, _, hgr, hort⟩ := transProjection_columns_spec hq hcorner haa
  have hcb (i : ℕ) : Commute g (b i) := by
    induction i with
    | zero => exact hcommE
    | succ i ih => exact hcomm.mul_right ih
  have hh (i j : ℕ) : star (star y * b i) * (star y * b j) = (star (b i) * b j) * g := by
    rw [star_mul, star_star]
    calc
      _ = star (b i) * (g * b j) := by dsimp [g]; noncomm_ring
      _ = _ := by rw [(hcb j).eq, ← mul_assoc]
  constructor
  · intro i j
    rw [hh, hh, hgr, hgr]
  · intro i j hij
    rw [hh, hort i j hij, zero_mul]

private theorem transProjection_graphInverse {p y : A} (hA : IsBaerStarRing A)
    (hp : IsStarProjection p) (hyp : y * p = y) (hpy : p * y = 0) :
    let k := p + y
    let g := leftProjection hA k
    let b := p * g * p
    b * (p + star y * y) = p ∧ (p + star y * y) * b = p ∧ g = k * b * star k := by
  dsimp only
  let k := p + y
  let g := leftProjection hA k
  let b := p * g * p
  let h := p + star y * y
  have hg : IsStarProjection g := (transProjection_left hA k).1
  have hkg : g * k = k := transProjection_fixed hA k
  have hpk : p * k = p := by
    rw [show k = p + y from rfl, mul_add, hp.isIdempotentElem.eq, hpy, add_zero]
  have hkp : k * p = k := by
    rw [show k = p + y from rfl, add_mul, hp.isIdempotentElem.eq, hyp]
  have hspy : star y * p = 0 := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, star_zero] using congrArg star hpy
  have hks : star k * k = h := by
    dsimp [k, h]
    rw [star_add, hp.isSelfAdjoint.star_eq, add_mul, mul_add p, mul_add (star y),
      hp.isIdempotentElem.eq, hpy, hspy, add_zero, zero_add]
  have hfix : k * p * g = g := by
    have hh : (g - k * p * g) * k = 0 := by
      rw [sub_mul, hkg, mul_assoc (k * p), hkg, mul_assoc k, hpk, hkp, sub_self]
    have hz := ((transProjection_left hA k).2 _).mp hh
    change (g - k * p * g) * g = 0 at hz
    rw [sub_mul, hg.isIdempotentElem.eq, mul_assoc (k * p), hg.isIdempotentElem.eq] at hz
    exact (sub_eq_zero.mp hz).symm
  have hfix' : g * p * star k = g := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hg.isSelfAdjoint.star_eq, mul_assoc]
      using congrArg star hfix
  have hgb : g = k * b * star k := by
    calc
      _ = k * p * g * p * star k := by rw [hfix, hfix']
      _ = _ := by dsimp [b]; noncomm_ring
  have hbh : b * h = p := by
    calc
      _ = p * (g * p * star k) * k := by rw [← hks]; dsimp [b]; noncomm_ring
      _ = p := by rw [hfix', mul_assoc p, hkg, hpk]
  have hsb : star b = b := by simp only [b, star_mul, hp.isSelfAdjoint.star_eq, hg.isSelfAdjoint.star_eq, mul_assoc]
  have hsh : star h = h := by rw [← hks, star_mul, star_star]
  have hhb : h * b = p := by
    simpa only [star_mul, hsb, hsh, hp.isSelfAdjoint.star_eq] using congrArg star hbh
  exact ⟨hbh, hhb, hgb⟩

private theorem transProjection_equiv (hA : IsBaerStarRing A) {r q v : A}
    (hr : IsFiniteProjection r) (hq : IsStarProjection q)
    (hvr : star v * v = r) (hvq : v * star v = q) :
    IsFiniteProjection q := by
  have hvrv : v * r = v := by
    have hh : v * (1 - r) = 0 := by
      apply transProjection_star_mul_zero hA
      simp only [star_mul, star_sub, star_one, hr.1.isSelfAdjoint.star_eq]
      calc
        _ = (1 - r) * (star v * v) * (1 - r) := by noncomm_ring
        _ = 0 := by rw [hvr, sub_mul, one_mul, hr.1.isIdempotentElem.eq, sub_self, zero_mul]
    exact sub_eq_zero.mp (by simpa [mul_sub] using hh : v - v * r = 0) |>.symm
  have hqv : q * v = v := by rw [← hvq, mul_assoc, hvr, hvrv]
  have hrsv : r * star v = star v := by
    simpa [star_mul, hr.1.isSelfAdjoint.star_eq] using congrArg star hvrv
  have hsvq : star v * q = star v := by
    simpa [star_mul, hq.isSelfAdjoint.star_eq] using congrArg star hqv
  refine ⟨hq, ?_⟩
  intro a ha
  have hqa : q * a = a := by
    calc
      q * a = q * (q * a * q) := congrArg (q * ·) ha.1.symm
      _ = a := by rw [← mul_assoc, ← mul_assoc, hq.isIdempotentElem.eq, ha.1]
  have haq : a * q = a := by
    calc
      a * q = q * a * q * q := congrArg (· * q) ha.1.symm
      _ = a := by rw [mul_assoc (q * a), hq.isIdempotentElem.eq, ha.1]
  have hb : r * (star v * a * v) * r = star v * a * v := by
    rw [← mul_assoc, ← mul_assoc, hrsv, mul_assoc (star v * a), hvrv]
  have hbs : (star v * a * v) * star (star v * a * v) = r := by
    simp only [star_mul, star_star]
    calc
      _ = star v * (a * (v * star v) * star a) * v := by noncomm_ring
      _ = r := by rw [hvq, haq, ha.2, hsvq, hvr]
  have hh' : v * (star (star v * a * v) * (star v * a * v)) * star v =
      v * r * star v := congrArg (fun t => v * t * star v) (hr.2 _ ⟨hb, hbs⟩)
  have hsaq : star a * q = star a := by
    simpa [star_mul, hq.isSelfAdjoint.star_eq] using congrArg star hqa
  have hqsa : q * star a = star a := by
    simpa [star_mul, hq.isSelfAdjoint.star_eq] using congrArg star haq
  calc
    star a * a = q * star a * q * a * q := by
      rw [hqsa, hsaq, mul_assoc (star a), haq]
    _ = v * (star (star v * a * v) * (star v * a * v)) * star v := by
      simp only [star_mul, star_star, ← hvq]
      noncomm_ring
    _ = q := by rw [hh', hvrv, hvq]

private noncomputable def tpSup (hA : IsBaerStarRing A) {I : Type*} (v : I → A) : A :=
  Classical.choose (transProjection_family hA v)

private theorem tpSupP (hA : IsBaerStarRing A) {I : Type*} (v : I → A) :
    IsStarProjection (tpSup hA v) :=
  (Classical.choose_spec (transProjection_family hA v)).1

private theorem tpSupA (hA : IsBaerStarRing A) {I : Type*} (v : I → A) (a : A) :
    a * tpSup hA v = 0 ↔ ∀ i, a * v i = 0 :=
  (Classical.choose_spec (transProjection_family hA v)).2 a

private theorem tpSupF (hA : IsBaerStarRing A) {I : Type*} (v : I → A) (i : I) :
    tpSup hA v * v i = v i :=
  transProjection_familyFixed (tpSupP hA v) (tpSupA hA v) i

private theorem tpSupL (hA : IsBaerStarRing A) {I : Type*} (v : I → A) {a : A}
    (h : ∀ i, a * v i = v i) : a * tpSup hA v = tpSup hA v := by
  have hh := (tpSupA hA v (1 - a)).mpr (by intro i; rw [sub_mul, one_mul, h, sub_self])
  exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hh)).symm

private theorem tpSup_ext (hA : IsBaerStarRing A) {I : Type*} (v : I → A) {a b : A}
    (ha : a * tpSup hA v = a) (hb : b * tpSup hA v = b)
    (h : ∀ i, a * v i = b * v i) : a = b := by
  have hh := (tpSupA hA v (a - b)).mpr (by intro i; rw [sub_mul, h, sub_self])
  rwa [sub_mul, ha, hb, sub_eq_zero] at hh

private theorem tpSup_ext_star (hA : IsBaerStarRing A) {I : Type*} (v : I → A) {a b : A}
    (ha : tpSup hA v * a = a) (hb : tpSup hA v * b = b)
    (h : ∀ i, star (v i) * a = star (v i) * b) : a = b := by
  apply star_injective
  apply tpSup_ext hA v (transProjection_fixStar (tpSupP hA v) ha)
    (transProjection_fixStar (tpSupP hA v) hb)
  intro i
  simpa only [star_mul, star_star] using congrArg star (h i)

private theorem tpSwap (hA : IsBaerStarRing A) {I : Type*} (u v : I → A)
    (hm : ∀ i j, star (u i) * u j = star (v i) * v j)
    (ho : ∀ i j, star (u i) * v j = 0) :
    ∃ J : A, star J = J ∧ J * J = 1 ∧ (∀ i, J * u i = v i) ∧ (∀ i, J * v i = u i) := by
  let w (i : I) := u i + v i
  let g := tpSup hA w
  have hg : IsStarProjection g := tpSupP hA w
  let J := g + g - 1
  have hJ : star J = J := by simp only [J, star_add, star_sub, star_one, hg.isSelfAdjoint.star_eq]
  have hJJ : J * J = 1 := by
    calc
      _ = g * g + g * g + g * g + g * g - g - g - g - g + 1 := by dsimp [J]; noncomm_ring
      _ = 1 := by rw [hg.isIdempotentElem.eq]; abel
  have hx (i j : I) : star (v i) * u j = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star (ho j i)
  have heq (i : I) : g * u i = g * v i := by
    have hh : star (u i - v i) * g = 0 := (tpSupA hA w _).mpr (by
      intro j
      simp only [w, star_sub, sub_mul, mul_add, ho, hx, hm, sub_zero, zero_sub, add_neg_cancel])
    have hh' := congrArg star hh
    simpa only [star_mul, star_star, hg.isSelfAdjoint.star_eq, star_zero, mul_sub,
      sub_eq_zero] using hh'
  have hu (i : I) : J * u i = v i := by
    have hh : g * (u i + v i) = u i + v i := tpSupF hA w i
    rw [mul_add, ← heq i] at hh
    rw [show J = g + g - 1 from rfl, sub_mul, add_mul, one_mul, hh]
    abel
  exact ⟨J, hJ, hJJ, hu, fun i => by rw [← hu i, ← mul_assoc, hJJ, one_mul]⟩

private theorem tpPack (hA : IsBaerStarRing A) {I : Type*} (u v w : I → A)
    (huv : ∀ i j, star (u i) * u j = star (v i) * v j)
    (huw : ∀ i j, star (u i) * u j = star (w i) * w j)
    (h₁ : ∀ i j, star (u i) * w j = 0) (h₂ : ∀ i j, star (w i) * v j = 0) :
    ∃ V : A, star V * V = 1 ∧ V * star V = 1 ∧
      (∀ i, V * u i = v i) ∧ (∀ i, star V * v i = u i) := by
  obtain ⟨J, hJ, hJJ, hJu, hJw⟩ := tpSwap hA u w huw h₁
  obtain ⟨K, hK, hKK, hKw, hKv⟩ := tpSwap hA w v (fun i j => (huw i j).symm.trans (huv i j)) h₂
  refine ⟨K * J, ?_, ?_, ?_, ?_⟩
  · rw [star_mul, hJ, hK]
    calc
      _ = J * (K * K) * J := by noncomm_ring
      _ = 1 := by rw [hKK, mul_one, hJJ]
  · rw [star_mul, hJ, hK]
    calc
      _ = K * (J * J) * K := by noncomm_ring
      _ = 1 := by rw [hJJ, mul_one, hKK]
  · intro i; rw [mul_assoc, hJu, hKw]
  · intro i; rw [star_mul, hJ, hK, mul_assoc, hKv, hJw]

private theorem tpMoveSupport (hA : IsBaerStarRing A) {I : Type*} (u v : I → A)
    {V : A} (hV : star V * V = 1) (hVu : ∀ i, V * u i = v i) :
    V * tpSup hA u * star V = tpSup hA v := by
  let r := tpSup hA u
  let s := tpSup hA v
  have hr : IsStarProjection r := tpSupP hA u
  have hs : IsStarProjection s := tpSupP hA v
  have hsr : (V * r * star V) * s = s := tpSupL hA v (by
    intro i
    rw [← hVu i]
    calc
      _ = V * r * (star V * V) * u i := by noncomm_ring
      _ = _ := by rw [hV, mul_one, mul_assoc, tpSupF hA u])
  have hsV : (s * V) * r = V * r := by
    apply tpSup_ext hA u
    · rw [mul_assoc (s * V), hr.isIdempotentElem.eq]
    · rw [mul_assoc V, hr.isIdempotentElem.eq]
    · intro i
      rw [mul_assoc (s * V), mul_assoc V, tpSupF hA u, mul_assoc s, hVu, tpSupF hA v]
  have h : s * (V * r * star V) = V * r * star V := by
    rw [← mul_assoc, ← mul_assoc, hsV]
  have hstar : star (V * r * star V) = V * r * star V := by simp only [star_mul, star_star, hr.isSelfAdjoint.star_eq, mul_assoc]
  have h' : (V * r * star V) * s = V * r * star V := by
    simpa only [star_mul, hstar, hs.isSelfAdjoint.star_eq] using congrArg star h
  exact h'.symm.trans hsr

private theorem tpEqSupport (hA : IsBaerStarRing A) {x y : A}
    (h : ∀ a : A, a * x = 0 ↔ a * y = 0) : leftProjection hA x = leftProjection hA y := by
  let e := leftProjection hA x
  let f := leftProjection hA y
  have he : IsStarProjection e := (transProjection_left hA x).1
  have hf : IsStarProjection f := (transProjection_left hA y).1
  have hh (a : A) : a * e = 0 ↔ a * f = 0 :=
    ((transProjection_left hA x).2 a).symm.trans ((h a).trans ((transProjection_left hA y).2 a))
  have h₁ := (hh (1 - e)).mp (by rw [sub_mul, one_mul, he.isIdempotentElem.eq, sub_self])
  have h₂ := (hh (1 - f)).mpr (by rw [sub_mul, one_mul, hf.isIdempotentElem.eq, sub_self])
  have h₁' : e * f = f := (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h₁)).symm
  have h₂' : f * e = e := (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h₂)).symm
  exact (transProjection_monoFixed he hf h₂').symm.trans h₁'

private theorem tpOneHalf (hA : IsBaerStarRing A) {e u v : A}
    (he : IsStarProjection e) (hu : star u * u = e) (hv : star v * v = e)
    (hue : u * e = u) (ho : star u * v = 0) :
    ∃ d : A, e * d = d ∧ d * e = d ∧ star d = d ∧ d + d = e ∧
      ∀ a, e * a = a → a * e = a → Commute d a := by
  let g := leftProjection hA (u + v)
  have hg : IsStarProjection g := (transProjection_left hA (u + v)).1
  let d := star u * g * u
  have hdu : d * e = d := by dsimp [d]; rw [mul_assoc, hue]
  have hds : star d = d := by simp only [d, star_mul, star_star, hg.isSelfAdjoint.star_eq, mul_assoc]
  have hld : e * d = d := by
    simpa only [star_mul, he.isSelfAdjoint.star_eq, hds] using congrArg star hdu
  have ho' : star v * u = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star ho
  have hh : star (u - v) * g = 0 := ((transProjection_left hA (u + v)).2 _).mp (by
    simp only [star_sub, sub_mul, mul_add, hu, hv, ho, ho', sub_zero, zero_sub, add_neg_cancel])
  have hgu : g * u = g * v := by
    have hh' := congrArg star hh
    simpa only [star_mul, hg.isSelfAdjoint.star_eq, star_star, star_zero, mul_sub, sub_eq_zero] using hh'
  have hgfix : g * (u + v) = u + v := transProjection_fixed hA (u + v)
  have hdd : d + d = e := by
    have hh := congrArg (star u * ·) hgfix
    rw [mul_add, ← hgu, mul_add, ← mul_assoc, mul_add, hu, ho, add_zero] at hh
    exact hh
  refine ⟨d, hld, hdu, hds, hdd, ?_⟩
  intro a ha h'a
  show d * a = a * d
  calc
    _ = d * a * e := by rw [mul_assoc d a e, h'a]
    _ = e * a * d := by rw [← hdd]; noncomm_ring
    _ = _ := by rw [ha]
private structure TPFrame {A : Type*} [Ring A] [StarRing A] (e : A) (I : Type*) where
  col : I → A
  right : ∀ i, col i * e = col i
  diag : ∀ i, star (col i) * col i = e
  cross : ∀ i j, i ≠ j → star (col i) * col j = 0

private def tpSubFrame {e : A} {I J : Type*} (F : TPFrame e I)
    (f : J → I) (hf : Function.Injective f) : TPFrame e J where
  col i := F.col (f i)
  right _ := F.right _
  diag _ := F.diag _
  cross _ _ h := F.cross _ _ (fun h' => h (hf h'))

private theorem TPFrame.ortho {e : A} {I : Type*} (F : TPFrame e I)
    (hA : IsBaerStarRing A) {x : A} (hx : ∀ i, x * F.col i = 0) :
    x * tpSup hA F.col = 0 :=
  (tpSupA hA F.col _).mpr hx

private theorem tpSup_cross (hA : IsBaerStarRing A) {I J : Type*} (u : I → A) (v : J → A)
    (h : ∀ i j, star (u i) * v j = 0) : tpSup hA u * tpSup hA v = 0 := by
  apply (tpSupA hA v _).mpr
  intro j
  have hh : star (v j) * tpSup hA u = 0 := (tpSupA hA u _).mpr (by
    intro i
    simpa only [star_mul, star_star, star_zero] using congrArg star (h i j))
  simpa only [star_mul, star_star, (tpSupP hA u).isSelfAdjoint.star_eq, star_zero]
    using congrArg star hh

private theorem tpMatchGram {e : A} {I : Type*} (F G : TPFrame e I) (i j : I) :
    star (F.col i) * F.col j = star (G.col i) * G.col j := by
  by_cases h : i = j
  · subst j
    rw [F.diag, G.diag]
  · rw [F.cross _ _ h, G.cross _ _ h]

private theorem tpSwapFrame (hA : IsBaerStarRing A) {e : A} {I : Type*}
    (F G : TPFrame e I) (h : ∀ i j, star (F.col i) * G.col j = 0) :
    ∃ V : A, star V * V = tpSup hA F.col ∧ V * star V = tpSup hA G.col ∧
      (∀ i, V * F.col i = G.col i) := by
  obtain ⟨J, hJ, hJJ, hF, _⟩ := tpSwap hA F.col G.col (tpMatchGram F G) h
  let r := tpSup hA F.col
  have hr : IsStarProjection r := tpSupP hA F.col
  refine ⟨J * r, ?_, ?_, ?_⟩
  · rw [star_mul, hr.isSelfAdjoint.star_eq, hJ]
    calc
      _ = r * (J * J) * r := by noncomm_ring
      _ = _ := by rw [hJJ, mul_one, hr.isIdempotentElem.eq]
  · rw [star_mul, hr.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc J r r, hr.isIdempotentElem.eq]
    exact tpMoveSupport hA F.col G.col (by rw [hJ, hJJ]) hF
  · intro i; rw [mul_assoc, tpSupF, hF]

private theorem tpFinishRoom (hA : IsBaerStarRing A) {p y q a : A}
    (hp : IsFiniteProjection p) (hyp : y * p = y)
    (hq : q = leftProjection hA y) (ha : q * a * q = a) (haa : a * star a = q)
    (hna : star a * a ≠ q) :
    ∃ p' r z : A, IsFiniteProjection p' ∧ ¬ IsFiniteProjection r ∧
      IsStarProjection r ∧ z * p' = z ∧ leftProjection hA z = r ∧
      ∃ F : TPFrame r ℕ, (∀ i, p' * F.col i = 0) ∧ (∀ i, r * F.col i = 0) ∧ p' * r = 0 := by
  classical
  have hqp : IsStarProjection q := hq ▸ (transProjection_left hA y).1
  let e := q - star a * a
  obtain ⟨he, hu, hg, ho⟩ := transProjection_columns_spec hqp ha haa
  let U : TPFrame e ℕ := ⟨transProjection_columns q a, fun i => (hu i).2, hg, ho⟩
  have he0 : e ≠ 0 := fun h => hna (sub_eq_zero.mp h).symm
  let E := tpSubFrame U (fun i => 2 * i) (by intro i j h; dsimp at h; omega)
  let M := tpSubFrame U (fun i => 4 * i) (by intro i j h; dsimp at h; omega)
  let O := tpSubFrame U (fun i => 2 * i + 1) (by intro i j h; dsimp at h; omega)
  let P := tpSup hA E.col
  let Q := tpSup hA M.col
  have hP : IsStarProjection P := tpSupP hA E.col
  have hQ : IsStarProjection Q := tpSupP hA M.col
  have hPQ : P * Q = Q := tpSupL hA M.col (by
    intro i
    have hh := tpSupF hA E.col (2 * i)
    change P * U.col (4 * i) = U.col (4 * i)
    change P * U.col (2 * (2 * i)) = U.col (2 * (2 * i)) at hh
    rw [show 4*i = 2*(2*i) by omega]
    exact hh)
  have hQP : Q * P = Q := transProjection_monoFixed hQ hP hPQ
  obtain ⟨J, hJ, hJ', hJE, _⟩ := tpPack hA E.col M.col O.col (tpMatchGram E M)
    (tpMatchGram E O) (fun i j => U.cross (2*i) (2*j+1) (by omega)) (fun i j => U.cross (2*i+1) (4*j) (by omega))
  have hJP : J * P * star J = Q := tpMoveSupport hA E.col M.col hJ hJE
  let k := J * P
  have hkP : star k * k = P := by
    calc
      _ = P * (star J * J) * P := by
        dsimp [k]; rw [star_mul, hP.isSelfAdjoint.star_eq]; noncomm_ring
      _ = _ := by rw [hJ, mul_one, hP.isIdempotentElem.eq]
  have hkQ : k * star k = Q := by
    dsimp [k]
    rw [star_mul, hP.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc J P P, hP.isIdempotentElem.eq, hJP]
  have ⟨hk₁, hk₂⟩ := transProjection_supportIsometry hA hP hQ hkP hkQ
  have hPk : P * k = k := by rw [← hk₂, ← mul_assoc, hPQ]
  have hPs := transProjection_starFix hP hk₁
  have hsP := transProjection_fixStar hP hPk
  let V := k + (1 - P)
  have hV : star V * V = 1 := by
    dsimp [V]
    rw [star_add, star_sub, star_one, hP.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add,
      hkP, mul_sub, mul_one, hsP, sub_self, sub_mul, one_mul, hPk, sub_self,
      hP.one_sub.isIdempotentElem.eq, add_zero, zero_add]
    abel
  let p' := V * p * star V
  have hpV : star (V * p) * (V * p) = p := by
    rw [star_mul, hp.1.isSelfAdjoint.star_eq]
    calc
      _ = p * (star V * V) * p := by noncomm_ring
      _ = p := by rw [hV, mul_one, hp.1.isIdempotentElem.eq]
  have hpV' : V * p * star (V * p) = p' := by
    rw [star_mul, hp.1.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc V p p, hp.1.isIdempotentElem.eq]
  have hp' : IsStarProjection p' := by
    have hs : star p' = p' := by simp only [p', star_mul, star_star, hp.1.isSelfAdjoint.star_eq, mul_assoc]
    have hi : p' * p' = p' := by
      calc
        _ = V * p * (star V * V) * p * star V := by dsimp [p']; noncomm_ring
        _ = _ := by rw [hV, mul_one, mul_assoc V p p, hp.1.isIdempotentElem.eq]
    exact ⟨hi, hs⟩
  have hpf : IsFiniteProjection p' := transProjection_equiv hA hp hp' hpV hpV'
  let H (j : ℕ) := tpSubFrame U (fun i => 4 * Nat.pair j i + 2)
    (by intro i k hh; dsimp at hh; exact (Nat.pair_eq_pair.mp (by omega : Nat.pair j i = Nat.pair j k)).2)
  let r := tpSup hA (H 0).col
  have hr : IsStarProjection r := tpSupP hA (H 0).col
  have hrInf : ¬ IsFiniteProjection r := by
    intro hfinite
    have hz := transProjection_noCommonGram hA hfinite (H 0).col
      (tpSupF hA (H 0).col) (fun i j => ((H 0).diag i).trans ((H 0).diag j).symm) (H 0).cross
    exact he0 (by rw [← (H 0).diag 0, hz, mul_zero])
  have hH₁ (j : ℕ) : P * tpSup hA (H j).col = tpSup hA (H j).col :=
    tpSupL hA (H j).col (fun i => by
      have hh := tpSupF hA E.col (2 * Nat.pair j i + 1)
      change P * U.col (2 * (2 * Nat.pair j i + 1)) = U.col (2 * (2 * Nat.pair j i + 1)) at hh
      change P * U.col (4 * Nat.pair j i + 2) = U.col (4 * Nat.pair j i + 2)
      rw [show 4*Nat.pair j i+2 = 2*(2*Nat.pair j i+1) by omega]
      exact hh)
  have hH₂ (j : ℕ) : Q * tpSup hA (H j).col = 0 :=
    tpSup_cross hA M.col (H j).col (fun i l => U.cross (4*i) (4*Nat.pair j l+2) (by omega))
  have hVOrth (j : ℕ) : star V * tpSup hA (H j).col = 0 := by
    let s := tpSup hA (H j).col
    have hks : star k * s = 0 := by
      have h := hH₂ j
      change Q * s = 0 at h
      rw [← transProjection_fixStar hQ hk₂, mul_assoc, h, mul_zero]
    dsimp only [V]
    rw [star_add, star_sub, star_one, hP.isSelfAdjoint.star_eq, add_mul, sub_mul, one_mul,
      hH₁, sub_self, hks, add_zero]
  have hHq (j : ℕ) : q * tpSup hA (H j).col = tpSup hA (H j).col :=
    tpSupL hA (H j).col (fun i => (hu (4*Nat.pair j i+2)).1)
  have hrq : r * q = r := transProjection_monoFixed hr hqp (hHq 0)
  let z := r * y * star V
  have hzp : z * p' = z := by
    calc
      _ = r * y * (star V * V) * p * star V := by dsimp [z, p']; noncomm_ring
      _ = _ := by rw [hV, mul_one, mul_assoc r y p, hyp]
  have hzr : leftProjection hA z = r := by
    have h₁ : leftProjection hA z = leftProjection hA (r * y) :=
      tpEqSupport hA (by
        intro c
        constructor
        · intro hh
          have hh' := congrArg (· * V) hh
          simpa only [z, mul_assoc, hV, mul_one, zero_mul] using hh'
        · intro hh
          simp only [z, ← mul_assoc, hh, zero_mul])
    have h₂ : leftProjection hA (r * y) = leftProjection hA r :=
      tpEqSupport hA (by
        intro c
        rw [← mul_assoc, (transProjection_left hA y).2 (c * r), ← hq, mul_assoc, hrq])
    have h₃ : leftProjection hA r = r := by
      have hf := transProjection_fixed hA r
      exact (transProjection_monoFixed (transProjection_left hA r).1 hr
        (transProjection_left_le hA hr.isIdempotentElem.eq)).symm.trans hf
    exact h₁.trans (h₂.trans h₃)
  have hpr : p' * r = 0 := by dsimp [p']; rw [mul_assoc, hVOrth 0, mul_zero]
  have h_disj (i j : ℕ) (h : i ≠ j) : ∀ a b, star ((H i).col a) * (H j).col b = 0 := by
    intro x y
    apply U.cross (4*Nat.pair i x+2) (4*Nat.pair j y+2)
    intro hh
    exact h (Nat.pair_eq_pair.mp (by omega : Nat.pair i x = Nat.pair j y)).1
  have hJ (i : ℕ) := tpSwapFrame hA (H 0) (H (i + 1)) (h_disj 0 _ (by omega))
  choose W hW hw hcol using hJ
  let F : TPFrame r ℕ := {
    col := W
    right i := (transProjection_supportIsometry hA hr (tpSupP hA (H (i + 1)).col)
      (hW i) (hw i)).1
    diag := hW
    cross i j hij := by
      have h₁ := (transProjection_supportIsometry hA hr (tpSupP hA (H (i + 1)).col)
        (hW i) (hw i)).2
      have h₂ := (transProjection_supportIsometry hA hr (tpSupP hA (H (j + 1)).col)
        (hW j) (hw j)).2
      calc
        _ = star (tpSup hA (H (i + 1)).col * W i) * (tpSup hA (H (j + 1)).col * W j) := by rw [h₁, h₂]
        _ = star (W i) * (tpSup hA (H (i + 1)).col * tpSup hA (H (j + 1)).col) * W j := by
          rw [star_mul, (tpSupP hA (H (i + 1)).col).isSelfAdjoint.star_eq]
          noncomm_ring
        _ = 0 := by rw [tpSup_cross hA _ _ (h_disj _ _ (by omega)), mul_zero, zero_mul] }
  have hWF (i : ℕ) : tpSup hA (H (i + 1)).col * W i = W i :=
    (transProjection_supportIsometry hA hr (tpSupP hA (H (i + 1)).col) (hW i) (hw i)).2
  refine ⟨p', r, z, hpf, hrInf, hr, hzp, hzr, F, ?_, ?_, hpr⟩
  · intro i
    change p' * W i = 0
    rw [← hWF i, ← mul_assoc, show p' * tpSup hA (H (i + 1)).col = 0 by
      dsimp [p']; rw [mul_assoc, hVOrth, mul_zero], zero_mul]
  · intro i
    change r * W i = 0
    rw [← hWF i, ← mul_assoc, show r * tpSup hA (H (i + 1)).col = 0 from
      tpSup_cross hA _ _ (h_disj 0 _ (by omega)), zero_mul]
private theorem tpStarZero {x y : A} (h : x * y = 0) : star y * star x = 0 := by
  simpa only [star_mul, star_zero] using congrArg star h

private theorem tpProjLP (hA : IsBaerStarRing A) {r : A} (hr : IsStarProjection r) :
    leftProjection hA r = r := by
  have h := transProjection_left_le hA hr.isIdempotentElem.eq
  exact (transProjection_monoFixed (transProjection_left hA r).1 hr h).symm.trans
    (transProjection_fixed hA r)

private theorem tpConjugateProj {r u : A} (hr : IsStarProjection r)
    (hu : star u * u = 1) : IsStarProjection (u * r * star u) := by
  constructor
  · show (u * r * star u) * (u * r * star u) = u * r * star u
    calc
      _ = u * r * (star u * u) * r * star u := by noncomm_ring
      _ = _ := by rw [hu, mul_one, mul_assoc u r r, hr.isIdempotentElem.eq]
  · show star (u*r*star u)=u*r*star u
    simp only [star_mul, star_star, hr.isSelfAdjoint.star_eq, mul_assoc]

private theorem tpUnitaryCorner {p r s J V : A}
    (hr : IsStarProjection r) (hs : IsStarProjection s)
    (hV₁ : star V * V = r) (hV₂ : V * star V = s)
    (hVr : V * r = V) (hsV : s * V = V)
    (hj : star J = J) (hJJ : J * J = r) (hJr : r * J = J) (hrJ : J * r = J) :
    let K := V * J * star V + (1 - s)
    star K = K ∧ K * K = 1 := by
  dsimp only
  let k := V * J * star V
  have hk : star k = k := by simp only [k, star_mul, star_star, hj, mul_assoc]
  have hsk : s * k = k := by simp only [k, ← mul_assoc, hsV]
  have hks : k * s = k := by
    simpa only [star_mul, hk, hs.isSelfAdjoint.star_eq] using congrArg star hsk
  have hkk : k * k = s := by
    calc
      _ = V * J * (star V * V) * J * star V := by dsimp [k]; noncomm_ring
      _ = _ := by rw [hV₁, mul_assoc V J r, hrJ, mul_assoc V J J, hJJ, hVr, hV₂]
  change star (k + (1-s)) = k + (1-s) ∧ (k + (1-s)) * (k + (1-s)) = 1
  constructor
  · simp only [star_add, star_sub, star_one, hk, hs.isSelfAdjoint.star_eq]
  · have h₁ : k * (1-s) = 0 := by rw [mul_sub, mul_one, hks, sub_self]
    have h₂ : (1-s) * k = 0 := by rw [sub_mul, one_mul, hsk, sub_self]
    rw [add_mul, mul_add, mul_add, h₁, h₂, hkk, hs.one_sub.isIdempotentElem.eq, add_zero, zero_add]
    abel

private theorem tpOrthoAdd {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : p*q = 0) : IsStarProjection (p+q) := by
  have hqp : q*p = 0 := by
    simpa only [hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using tpStarZero hpq
  refine ⟨?_, ?_⟩
  · show (p+q)*(p+q)=p+q
    rw [add_mul, mul_add, mul_add, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq,
      hpq, hqp, add_zero, zero_add]
  · show star (p+q)=p+q
    simp only [star_add, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]

private theorem tpDoubleReg {r d : A} (hdd : d+d=r) {a : A} (ha : a*r=a) :
    a + a = 0 → a = 0 := by
  intro h
  calc
    a = a * (d+d) := by rw [hdd, ha]
    _ = (a+a)*d := by rw [mul_add, add_mul]
    _ = 0 := by rw [h, zero_mul]

private theorem tpRotations (hA : IsBaerStarRing A) {p r z : A}
    (hp : IsStarProjection p) (hr : IsStarProjection r)
    (hpr : p*r=0) (hzr : leftProjection hA z = r) (hzp : z*p=z)
    (F B : TPFrame r ℕ)
    (hpF : ∀ i, p * F.col i = 0) (hpB : ∀ i, p * B.col i = 0)
    (hrF : ∀ i, r * F.col i = 0)
    (hFB : ∀ i j, star (F.col i) * B.col j = 0) :
    ∃ t D x : A, star t = t ∧ r*t=t ∧ t*r=t ∧ r*D=D ∧ D*p=D ∧
      leftProjection hA D = r ∧ D * star D = r - t*t ∧
      tpSup hA F.col * x = x ∧
      (∀ i, star (F.col i) * x = t^i * D) := by
  have hrz : r*z=z := by rw [← hzr, transProjection_fixed]
  have hpz : p*z=0 := by rw [← hrz, ← mul_assoc, hpr, zero_mul]
  have hrp : r*p=0 := by
    simpa only [hp.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq] using tpStarZero hpr
  let g := leftProjection hA (p+z)
  let s := p+r
  let b := p*g*p
  have hs : IsStarProjection s := tpOrthoAdd hp hr hpr
  have hg : IsStarProjection g := (transProjection_left hA (p+z)).1
  have hsg : s*g=g := transProjection_left_le hA (by
    simp only [s, add_mul, mul_add, hp.isIdempotentElem.eq, hpz, hrz, hrp, add_zero, zero_add])
  have hgs := transProjection_monoFixed hg hs hsg
  have hsp : s*p=p := by simp only [s, add_mul, hp.isIdempotentElem.eq, hrp, add_zero]
  have hsr : s*r=r := by simp only [s, add_mul, hr.isIdempotentElem.eq, hpr, zero_add]
  let J := g+g-s
  have hj : star J = J :=
    by simp only [J, star_sub, star_add, hg.isSelfAdjoint.star_eq, hs.isSelfAdjoint.star_eq]
  have hJs : J*s=J := by simp only [J, sub_mul, add_mul, hgs, hs.isIdempotentElem.eq]
  have hsJ : s*J=J := by simp only [J, mul_sub, mul_add, hsg, hs.isIdempotentElem.eq]
  have hJJ : J*J=s := by
    calc
      _ = g*g+g*g+g*g+g*g-g*s-g*s-s*g-s*g+s*s := by dsimp [J]; noncomm_ring
      _ = _ := by rw [hg.isIdempotentElem.eq, hgs, hsg, hs.isIdempotentElem.eq]; abel
  let T := p*J*p
  let D := r*J*p
  let t := -(r*J*r)
  have ht : star t = t := by simp only [t, star_neg, star_mul, hr.isSelfAdjoint.star_eq, hj, mul_assoc]
  have hrt : r*t=t := by simp only [t, mul_neg, ← mul_assoc, hr.isIdempotentElem.eq]
  have htr : t*r=t := transProjection_fixStar hr hrt |> fun h => by rwa [ht] at h
  have hrD : r*D=D := by simp only [D, ← mul_assoc, hr.isIdempotentElem.eq]
  have hDp : D*p=D := by simp only [D, mul_assoc, hp.isIdempotentElem.eq]
  have hpT : p*T=T := by simp only [T, ← mul_assoc, hp.isIdempotentElem.eq]
  have hTp : T*p=T := by simp only [T, mul_assoc, hp.isIdempotentElem.eq]
  have hDs : star D = p*J*r := by simp only [D, star_mul, hp.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq, hj, mul_assoc]
  have hJp : J*p = T+D := by
    calc
      _ = s*(J*p) := by rw [← mul_assoc, hsJ]
      _ = _ := by dsimp [s, T, D]; noncomm_ring
  have hJr : J*r = star D - t := by
    calc
      _ = s*(J*r) := by rw [← mul_assoc, hsJ]
      _ = _ := by rw [hDs]; dsimp [s, t]; noncomm_ring
  have hDT : D*T=t*D := by
    have hh : r*(J*J)*p=0 := by rw [hJJ, mul_assoc r s p, hsp, hrp]
    calc
      _ = r*J*(J*p) - r*J*D := by
        rw [hJp,mul_add,add_sub_cancel_right]
        simp only [D,mul_assoc,hpT]
      _ = -(r*J*D) := by
        rw [← mul_assoc (r*J) J p, mul_assoc r J J, hh, zero_sub]
      _ = _ := by
        dsimp [t]
        rw [neg_mul,mul_assoc (r*J),hrD]
  have hDD : D*star D=r-t*t := by
    have hh : r*J*(J*r)=r := by
      calc
        _ = r*(J*J)*r := by noncomm_ring
        _ = r := by rw [hJJ, mul_assoc, hsr, hr.isIdempotentElem.eq]
    rw [hJr, mul_sub, show r*J = D-t by
      have hh := congrArg star hJr
      rw [star_mul, hr.isSelfAdjoint.star_eq, hj, star_sub, star_star, ht] at hh
      exact hh] at hh
    have htds : t*star D=0 := by
      rw [hDs, ← mul_assoc t (p*J) r, ← mul_assoc t p J, show t*p=0 by
        calc
          _ = (t*r)*p := by rw [htr]
          _ = 0 := by rw [mul_assoc,hrp,mul_zero], zero_mul, zero_mul]
    have hDt : D*t=0 := by rw [← hDp, mul_assoc, show p*t=0 by rw [← hrt, ← mul_assoc, hpr, zero_mul], mul_zero]
    rw [sub_mul, sub_mul, htds, hDt, sub_zero, zero_sub, sub_neg_eq_add] at hh
    exact (eq_sub_of_add_eq hh)
  have hb₀ := transProjection_graphInverse hA hp hzp hpz
  change b*(p+star z*z)=p ∧ (p+star z*z)*b=p ∧ g=(p+z)*b*star (p+z) at hb₀
  obtain ⟨hb, hb', hgb⟩ := hb₀
  have hbp : b*p=b := by dsimp [b]; rw [mul_assoc, hp.isIdempotentElem.eq]
  have hpg : p*(p+z)=p := by simp only [mul_add, hp.isIdempotentElem.eq, hpz, add_zero]
  have hgp : star (p+z)*p=p := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hpg
  have hrg : r*(p+z)=z := by simp only [mul_add, hrp, hrz, zero_add]
  have hrgb : r*g*p=z*b := by
    rw [hgb, ← mul_assoc, ← mul_assoc, hrg, mul_assoc (z*b), hgp, mul_assoc z, hbp]
  have hDb : D = (z+z)*b := by
    change r*(g+g-s)*p = _
    rw [mul_sub, mul_add, sub_mul, add_mul, hrgb, mul_assoc r s p,
      hsp, hrp, sub_zero, add_mul]
  obtain ⟨d, _, _, _, hdd, _⟩ := tpOneHalf hA hr (F.diag 0) (F.diag 1) (F.right 0) (F.cross 0 1 (by omega))
  have hDL : leftProjection hA D = r := by
    rw [← hzr]
    apply tpEqSupport hA
    intro c
    constructor
    · intro hh
      have hh' := congrArg (· * (p+star z*z)) hh
      rw [hDb, mul_assoc c, mul_assoc (z+z), hb, add_mul, hzp, mul_add, zero_mul] at hh'
      have hc : (c*r)+(c*r)=0 := by
        have h := ((transProjection_left hA z).2 (c+c)).mp (by rwa [add_mul])
        rwa [hzr, add_mul] at h
      have hc' : c*r=0 := tpDoubleReg hdd (by rw [mul_assoc, hr.isIdempotentElem.eq]) hc
      exact ((transProjection_left hA z).2 c).mpr (by rwa [hzr])
    · intro hh
      rw [hDb, ← mul_assoc, mul_add, hh, add_zero, zero_mul]
  -- Use disjoint copies of r as successive second coordinates.
  let E (i : ℕ) := F.col i * star (F.col i)
  have hE (i : ℕ) : IsStarProjection (E i) := by
    refine ⟨?_, ?_⟩
    · show E i*E i=E i
      calc
        _ = F.col i*(star (F.col i)*F.col i)*star (F.col i) := by dsimp [E]; noncomm_ring
        _ = _ := by rw [F.diag i, F.right i]
    · show star (E i)=E i
      simp only [E, star_mul, star_star]
  have hpE (i : ℕ) : p*E i=0 := by simp only [E, ← mul_assoc, hpF, zero_mul]
  have hup (i : ℕ) : F.col i*p=0 := by
    calc
      _=(F.col i*r)*p := by rw [F.right]
      _=0 := by rw [mul_assoc,hrp,mul_zero]
  let f (i : ℕ) := p+F.col i
  let s' (i : ℕ) := p+E i
  have hs' i : IsStarProjection (s' i) := tpOrthoAdd hp (hE i) (hpE i)
  have hfu (i : ℕ) : star (f i)*f i=s := by
    have hh : star (F.col i)*p=0 := by
      simpa only [hp.isSelfAdjoint.star_eq] using tpStarZero (hpF i)
    simp only [f, s, star_add, hp.isSelfAdjoint.star_eq, add_mul, mul_add,
      hp.isIdempotentElem.eq, F.diag, hpF, hh, add_zero, zero_add]
  have huf (i : ℕ) : f i*star (f i)=s' i := by
    have hh : F.col i*p=0 := by rw [← F.right i, mul_assoc, hrp, mul_zero]
    have hh' : p*star (F.col i)=0 := by
      simpa only [hp.isSelfAdjoint.star_eq, star_star] using tpStarZero hh
    simp only [f, s', E, star_add, hp.isSelfAdjoint.star_eq, add_mul, mul_add,
      hp.isIdempotentElem.eq, hh, hh', add_zero, zero_add]
  have hff (i : ℕ) := transProjection_supportIsometry hA hs (hs' i) (hfu i) (huf i)
  let K (i : ℕ) := f i*J*star (f i)+(1-s' i)
  have hK (i : ℕ) : star (K i)=K i ∧ K i*K i=1 :=
    tpUnitaryCorner (p := p) hs (hs' i) (hfu i) (huf i) (hff i).1 (hff i).2 hj hJJ hsJ hJs
  have hfo (i j : ℕ) (hij : i ≠ j) : star (f i)*F.col j=0 := by
    simp only [f, star_add, hp.isSelfAdjoint.star_eq, add_mul, hpF, F.cross _ _ hij, add_zero]
  have hKo (i j : ℕ) (hij : i ≠ j) : K i*F.col j=F.col j := by
    have h₁ : s' i*F.col j=0 := by
      rw [← huf i, mul_assoc, hfo _ _ hij, mul_zero]
    simp only [K, add_mul, mul_assoc (f i*J), hfo _ _ hij, mul_zero,
      sub_mul, one_mul, h₁, sub_zero, zero_add]
  have hKp (i : ℕ) : K i*p=T+F.col i*D := by
    have h₁ : star (f i)*p=p := by
      have hh : star (F.col i)*p=0 := by
        simpa only [hp.isSelfAdjoint.star_eq] using tpStarZero (hpF i)
      simp only [f, star_add, hp.isSelfAdjoint.star_eq, add_mul, hp.isIdempotentElem.eq, hh, add_zero]
    have h₂ : s' i*p=p := by
      rw [← huf i, mul_assoc, h₁]
      have hh : F.col i*p=0 := by
        calc
          _=(F.col i*r)*p := by rw [F.right]
          _=0 := by rw [mul_assoc,hrp,mul_zero]
      simp only [f,add_mul,hp.isIdempotentElem.eq,hh,add_zero]
    rw [show K i = f i*J*star (f i)+(1-s' i) from rfl, add_mul, mul_assoc (f i*J), h₁,
      sub_mul, one_mul, h₂, sub_self, add_zero, mul_assoc, hJp]
    have h₃ : p*D=0 := by rw [← hrD, ← mul_assoc, hpr, zero_mul]
    have h₄ : F.col i*T=0 := by rw [← hpT, ← mul_assoc, hup, zero_mul]
    simp only [f, mul_add, add_mul, hpT, h₃, h₄, add_zero, zero_add]
  have hKu (i : ℕ) : K i*F.col i=star D-F.col i*t := by
    have h₁ : star (f i)*F.col i=r := by
      simp only [f, star_add, hp.isSelfAdjoint.star_eq, add_mul, hpF, F.diag, zero_add]
    have h₂ : s' i*F.col i=F.col i := by
      rw [← huf i, mul_assoc, h₁]
      simp only [f, add_mul, hpr, F.right, zero_add]
    rw [show K i = f i*J*star (f i)+(1-s' i) from rfl, add_mul, mul_assoc (f i*J), h₁,
      sub_mul, one_mul, h₂, sub_self, add_zero, mul_assoc, hJr]
    have h₃ : p*star D=star D := transProjection_starFix hp hDp
    have h₄ : F.col i*star D=0 := by
      rw [← h₃, ← mul_assoc, hup, zero_mul]
    have h₅ : p*t=0 := by rw [← hrt, ← mul_assoc, hpr, zero_mul]
    simp only [f, mul_sub, add_mul, h₃, h₄, h₅, add_zero, zero_add]
  let U : ℕ → A := Nat.rec 1 (fun i v => v*K i)
  have hU₀ : U 0=1 := rfl
  have hU₁ (i : ℕ) : U (i+1)=U i*K i := rfl
  have hU (i : ℕ) : star (U i)*U i=1 := by
    induction i with
    | zero => simp only [hU₀, star_one, one_mul]
    | succ i ih =>
      rw [hU₁, star_mul, (hK i).1]
      calc
        _ = K i*(star (U i)*U i)*K i := by noncomm_ring
        _ = _ := by rw [ih, mul_one, (hK i).2]
  have hUo (i j : ℕ) (h : i ≤ j) : U i * F.col j=F.col j := by
    induction i with
    | zero => rw [hU₀, one_mul]
    | succ i ih => rw [hU₁, mul_assoc, hKo _ _ (by omega), ih (by omega)]
  let v (i : ℕ) := U (i+1)*F.col i
  have hr' (i : ℕ) : v i*r=v i := by rw [show v i = U (i+1)*F.col i from rfl, mul_assoc, F.right]
  have hvd (i : ℕ) : star (v i)*v i=r := by
    calc
      _ = star (F.col i)*(star (U (i+1))*U (i+1))*F.col i := by dsimp [v]; rw [star_mul]; noncomm_ring
      _ = _ := by rw [hU (i+1), mul_one, F.diag i]
  have hvc (i j : ℕ) (hne : i ≠ j) : star (v i)*v j=0 := by
    wlog hij : i < j generalizing i j
    · simpa only [star_star] using tpStarZero (this j i (fun he => hne he.symm) (by omega))
    have hh (n : ℕ) (hn : i+1 ≤ n) : star (v i)*U n=star (F.col i) := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn' : n=i
        · subst n
          calc
            _ = star (F.col i)*(star (U (i+1))*U (i+1)) := by dsimp [v]; rw [star_mul, mul_assoc]
            _ = _ := by rw [hU (i+1), mul_one]
        · rw [hU₁, ← mul_assoc, ih (by omega)]
          simpa only [(hK n).1, star_mul, star_star] using congrArg star (hKo n i (by omega))
    rw [show v j = U (j+1)*F.col j from rfl, ← mul_assoc, hh (j+1) (by omega), F.cross _ _ hne]
  have hBv (i j : ℕ) : star (B.col i)*v j=0 := by
    have hBu (i j : ℕ) : star (B.col i)*F.col j=0 := by
      simpa only [star_star] using tpStarZero (hFB j i)
    have hBp (i : ℕ) : star (B.col i)*p=0 := by
      simpa only [hp.isSelfAdjoint.star_eq] using tpStarZero (hpB i)
    have hh (n : ℕ) : star (B.col i)*U n=star (B.col i) := by
      induction n with
      | zero => rw [hU₀, mul_one]
      | succ n ih =>
        rw [hU₁, ← mul_assoc, ih]
        have h₁ : star (B.col i)*f n=0 := by simp only [f, mul_add, hBp, hBu, add_zero]
        have h₂ : star (B.col i)*s' n=0 := by rw [← huf n, ← mul_assoc, h₁, zero_mul]
        rw [show K n = f n*J*star (f n)+(1-s' n) from rfl,
          mul_add, ← mul_assoc, ← mul_assoc, h₁, zero_mul, zero_mul, zero_add,
          mul_sub, mul_one, h₂, sub_zero]
    rw [show v j=U (j+1)*F.col j from rfl, ← mul_assoc, hh (j+1), hBu]
  let G : TPFrame r ℕ := ⟨v, hr', hvd, hvc⟩
  obtain ⟨W, hW, hW', hWF, _⟩ :=
    tpPack hA F.col G.col B.col (tpMatchGram F G) (tpMatchGram F B) hFB hBv
  let x := tpSup hA F.col*star W*p
  have hx : tpSup hA F.col*x=x := by
    dsimp only [x]
    simp only [← mul_assoc, (tpSupP hA F.col).isIdempotentElem.eq]
  have hPu (i : ℕ) : p*U i*p = p*T^i := by
    induction i with
    | zero => simp only [hU₀,mul_one,pow_zero,hp.isIdempotentElem.eq]
    | succ i ih =>
      rw [hU₁,← mul_assoc p (U i),mul_assoc (p*U i),hKp,mul_add]
      have hh : (p*U i)*(F.col i*D)=0 := by
        rw [mul_assoc p (U i),← mul_assoc (U i),hUo i i le_rfl,← mul_assoc,hpF,zero_mul]
      rw [hh, add_zero]
      calc
        _ = (p*U i*p)*T := by simp only [mul_assoc,hpT]
        _ = _ := by rw [ih,mul_assoc,pow_succ]
  have hPv (i : ℕ) : p*v i=T^i*star D := by
    rw [show v i=U (i+1)*F.col i from rfl, hU₁, mul_assoc (U i), hKu, mul_sub,
      ← mul_assoc (U i) (F.col i), hUo i i le_rfl, mul_sub, ← mul_assoc p (F.col i), hpF, zero_mul, sub_zero]
    have hh : p*star D=star D := transProjection_starFix hp hDp
    have hs (n : ℕ) : p*(T^n*star D)=T^n*star D := by
      cases n with
      | zero => simp only [pow_zero, one_mul, hh]
      | succ n => simp only [pow_succ',← mul_assoc,hpT]
    calc
      _ = (p*U i*p)*star D := by simp only [mul_assoc,hh]
      _ = _ := by rw [hPu,mul_assoc,hs]
  have hsT : star T=T := by simp only [T, star_mul, hp.isSelfAdjoint.star_eq, hj, mul_assoc]
  refine ⟨t,D,x,ht,hrt,htr,hrD,hDp,hDL,hDD,hx,?_⟩
  intro i
  have h₁ : star (F.col i)*tpSup hA F.col=star (F.col i) := transProjection_fixStar (tpSupP hA F.col) (tpSupF hA F.col i)
  rw [show x=tpSup hA F.col*star W*p from rfl, ← mul_assoc, ← mul_assoc, h₁]
  have h₂ : star (F.col i)*star W=star (v i) := by
    simpa only [star_mul] using congrArg star (hWF i)
  rw [h₂]
  have hh : star (v i)*p=D*T^i := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, star_star, star_pow, hsT]
      using congrArg star (hPv i)
  rw [hh]
  clear h₁ h₂ hh
  induction i with
  | zero => simp only [pow_zero,one_mul,mul_one]
  | succ i ih =>
    calc
      D*T^(i+1)=(D*T^i)*T := by simp only [pow_succ,mul_assoc]
      _=t^i*(D*T) := by simp only [ih,mul_assoc]
      _=t^(i+1)*D := by simp only [hDT,pow_succ,mul_assoc]
private theorem tpGraph (hA : IsBaerStarRing A) {e : A} {I : Type*}
    (F : TPFrame e I) (o : I) (a : I → A) :
    ∃ G : A, IsStarProjection G ∧ ∀ x : A, (G*x=x ↔
      tpSup hA F.col*x=x ∧ ∀ i, star (F.col i)*x = a i*(star (F.col o)*x)) := by
  obtain ⟨G, hG, h⟩ := hA (insert (1-tpSup hA F.col)
    (Set.range fun i => star (F.col i)-a i*star (F.col o)))
  refine ⟨G, hG, fun x => (h x).symm.trans ?_⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_range, sub_mul, one_mul, sub_eq_zero, mul_assoc]
  exact and_congr_left' eq_comm

private theorem tpGraph_span (hA : IsBaerStarRing A) {e G : A} {I : Type*}
    (F : TPFrame e I) (o : I) (a : I → A) (hG : IsStarProjection G)
    (h : ∀ x : A, G*x=x ↔ tpSup hA F.col*x=x ∧
      ∀ i, star (F.col i)*x = a i*(star (F.col o)*x)) : tpSup hA F.col*G=G :=
  ((h G).mp hG.isIdempotentElem.eq).1

private theorem tpGraph_equation (hA : IsBaerStarRing A) {e G : A} {I : Type*}
    (F : TPFrame e I) (o : I) (a : I → A) (hG : IsStarProjection G)
    (h : ∀ x : A, G*x=x ↔ tpSup hA F.col*x=x ∧
      ∀ i, star (F.col i)*x = a i*(star (F.col o)*x)) (i : I) :
    star (F.col i)*G = a i*(star (F.col o)*G) := ((h G).mp hG.isIdempotentElem.eq).2 i

private theorem tpGraph_uniq {g h : A} (hg : IsStarProjection g) (hh : IsStarProjection h)
    (hfix : ∀ x, g*x=x ↔ h*x=x) : g=h := by
  have h₁ : g*h=h := (hfix h).mpr hh.isIdempotentElem.eq
  have h₂ : h*g=g := (hfix g).mp hg.isIdempotentElem.eq
  exact (transProjection_monoFixed hg hh h₂).symm.trans h₁

private theorem TPFrame.comp {e : A} {I : Type*} [DecidableEq I] (F : TPFrame e I)
    (i j : I) (x : A) (h : e*x=x) :
    star (F.col i)*(F.col j*x) = if i=j then x else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl, ← mul_assoc, F.diag, h]
  · rw [if_neg hij, ← mul_assoc, F.cross _ _ hij, zero_mul]

private theorem tpStarLeftFix {p a : A} (hp : IsStarProjection p) (h : p*a=a) (ha : star a=a) :
    a*p=a := by
  have hh := transProjection_fixStar hp h
  rwa [ha] at hh

private theorem tpDiagSymm (hA : IsBaerStarRing A) {e d K : A} {I : Type*}
    (F : TPFrame e I) (hd : star d=d) (he : e*d=d)
    (hK : tpSup hA F.col*K=K) (hK' : K*tpSup hA F.col=K)
    (hdiag : ∀ i, K*F.col i=F.col i*d) :
    star K=K := by
  classical
  apply tpSup_ext hA F.col (transProjection_fixStar (tpSupP hA F.col) hK) hK'
  intro i
  apply tpSup_ext_star hA F.col
  · have hh := transProjection_starFix (tpSupP hA F.col) hK'
    rw [← mul_assoc, hh]
  · rw [← mul_assoc, hK]
  · intro j
    rw [hdiag i, F.comp j i d he]
    have hh := congrArg star (show star (F.col i)*(K*F.col j) = if i=j then d else 0 by rw [hdiag, F.comp i j _ he])
    simp only [star_mul, star_star, ← mul_assoc] at hh
    by_cases hij : i=j
    · subst j
      simpa only [if_true, hd, mul_assoc] using hh
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [if_neg hij, star_zero] at hh
      simpa only [if_neg hji, mul_assoc] using hh

private theorem tpDiagGraph (hA : IsBaerStarRing A) {e G d K : A} {I : Type*}
    (F : TPFrame e I) (o : I) (a : I → A) (hG : IsStarProjection G)
    (hg : ∀ x : A, G*x=x ↔ tpSup hA F.col*x=x ∧
      ∀ i, star (F.col i)*x = a i*(star (F.col o)*x))
    (hd : star d=d) (hde : e*d=d)
    (hK : tpSup hA F.col*K=K) (hK' : K*tpSup hA F.col=K)
    (hdiag : ∀ i, K*F.col i=F.col i*d) (hcom : ∀ i, Commute d (a i)) :
    Commute (star (F.col o)*G*F.col o) d := by
  have hKstar := tpDiagSymm hA F hd hde hK hK' hdiag
  have hrow (i : I) : star (F.col i)*K=d*star (F.col i) := by
    simpa only [star_mul, star_star, hd, hKstar] using congrArg star (hdiag i)
  have hfix : G*(K*G)=K*G := (hg _).mpr ⟨by rw [← mul_assoc, hK], fun i => by
    rw [← mul_assoc, hrow i, mul_assoc, tpGraph_equation hA F o a hG hg, ← mul_assoc, (hcom i).eq,
      mul_assoc, ← mul_assoc d, ← hrow o, mul_assoc]⟩
  have hfix' : G*K*G=G*K := by
    simpa only [star_mul, star_star, hKstar, hG.isSelfAdjoint.star_eq, ← mul_assoc] using congrArg star hfix
  have hcc : G*K=K*G := hfix'.symm.trans (by simpa only [mul_assoc] using hfix)
  show (star (F.col o)*G*F.col o)*d=d*(star (F.col o)*G*F.col o)
  calc
    _ = star (F.col o)*(G*K)*F.col o := by
      rw [mul_assoc (star (F.col o)*G), ← hdiag, ← mul_assoc, mul_assoc (star (F.col o)) G K]
    _ = (star (F.col o)*K)*G*F.col o := by rw [hcc]; noncomm_ring
    _ = _ := by rw [hrow]; noncomm_ring

private theorem tpGraph_coeffComm (hA : IsBaerStarRing A) {e G t : A} {I : Type*}
    (F B : TPFrame e I) (o : I) (a : I → A)
    (he : IsStarProjection e) (hG : IsStarProjection G) (ht : star t=t)
    (hte : e*t=t) (heB : e*B.col o=0)
    (hFB : ∀ i j, star (F.col i)*B.col j=0)
    (hg : ∀ x : A, G*x=x ↔ tpSup hA F.col*x=x ∧
      ∀ i, star (F.col i)*x = a i*(star (F.col o)*x))
    (ha : ∀ i, e*a i=a i ∧ a i*e=a i ∧ Commute (a i) t) :
    Commute (star (F.col o)*G*F.col o) t := by
  have hte' : t*e=t := tpStarLeftFix he hte ht
  let z := B.col o*t
  have hze : z*e=z := by dsimp [z]; rw [mul_assoc, hte']
  have hez : e*z=0 := by dsimp [z]; rw [← mul_assoc, heB, zero_mul]
  let d := e * leftProjection hA (e+z) * e
  have hdE : d*e=d := by dsimp [d]; rw [mul_assoc, he.isIdempotentElem.eq]
  have hEd : e*d=d := by simp only [d,← mul_assoc,he.isIdempotentElem.eq]
  have hd : star d=d := by
    simp only [d, star_mul, he.isSelfAdjoint.star_eq, (transProjection_left hA (e+z)).1.isSelfAdjoint.star_eq, mul_assoc]
  have hz : star z*z=t*t := by
    calc
      _ = t*(star (B.col o)*B.col o)*t := by dsimp [z]; rw [star_mul, ht]; noncomm_ring
      _ = _ := by rw [B.diag, mul_assoc, hte]
  have hdInv := transProjection_graphInverse hA he hze hez
  change d*(e+star z*z)=e ∧ (e+star z*z)*d=e ∧ _ at hdInv
  rw [hz] at hdInv
  have htD : Commute t d := by
    show t*d=d*t
    have h₁ : (e+t*t)*t=t*(e+t*t) := by rw [add_mul,mul_add,hte,hte',mul_assoc]
    calc
      _ = d*(e+t*t)*t*d := by rw [hdInv.1,hte]
      _ = d*((e+t*t)*t)*d := by noncomm_ring
      _ = d*(t*(e+t*t))*d := by rw [h₁]
      _ = _ := by simp only [mul_assoc,hdInv.2.1,hte']
  let c := t*d
  have hc : star c=c := by simp only [c, star_mul, ht, hd, htD.eq]
  have hEc : e*c=c := by dsimp [c]; rw [← mul_assoc, hte]
  have hcomm (i : I) : Commute d (a i) := by
    have hh : Commute (e+t*t) (a i) := by
      show (e+t*t)*a i=a i*(e+t*t)
      rw [add_mul, mul_add, (ha i).1, (ha i).2.1, ((ha i).2.2.mul_right (ha i).2.2).eq]
    show d*a i=a i*d
    calc
      _ = d*a i*((e+t*t)*d) := by rw [hdInv.2.1,mul_assoc d (a i) e,(ha i).2.1]
      _ = d*(a i*(e+t*t))*d := by noncomm_ring
      _ = d*((e+t*t)*a i)*d := by rw [← hh.eq]
      _ = d*(e+t*t)*a i*d := by noncomm_ring
      _ = _ := by rw [hdInv.1, (ha i).1]
  have hcommC (i : I) : Commute c (a i) := ((ha i).2.2.symm.mul_left (hcomm i))
  obtain ⟨J, hJ, hJJ, _, hJB⟩ := tpSwap hA F.col B.col (tpMatchGram F B) hFB
  let v (i : I) := F.col i + B.col i*t
  let S := tpSup hA v
  let R := tpSup hA F.col
  have hR : IsStarProjection R := tpSupP hA F.col
  have hRF (i : I) : R*F.col i=F.col i := tpSupF hA F.col i
  have hSF (i : I) : S*F.col i = v i*d := by
    have hh (j : I) : star (v j)*(F.col i-v i*d)=0 := by
      have hoff (j k : I) : star (B.col j)*F.col k=0 := by
        simpa only [star_star] using tpStarZero (hFB k j)
      have hd' : star (v j)*F.col i = star (F.col j)*F.col i := by
        simp only [v, star_add, star_mul, ht, add_mul, mul_assoc, hoff, mul_zero, add_zero]
      have hvv : star (v j)*v i = star (F.col j)*F.col i+t*(star (B.col j)*B.col i)*t := by
        calc
          _ = star (F.col j)*F.col i+(star (F.col j)*B.col i)*t+
              t*(star (B.col j)*F.col i)+t*(star (B.col j)*B.col i)*t := by
            simp only [v,star_add,star_mul,ht]
            noncomm_ring
          _ = _ := by simp only [hFB,hoff,zero_mul,mul_zero,add_zero]
      rw [mul_sub, ← mul_assoc, hd', hvv]
      by_cases eij : j=i
      · subst j
        rw [F.diag,B.diag,hte',hdInv.2.1,sub_self]
      · rw [F.cross _ _ eij, B.cross _ _ eij, mul_zero, zero_mul, add_zero, zero_mul, sub_self]
    have hh' : S*(F.col i-v i*d)=0 := by
      have h := (tpSupA hA v (star (F.col i-v i*d))).mpr (by
        intro j; simpa only [star_star] using tpStarZero (hh j))
      simpa only [star_star, (tpSupP hA v).isSelfAdjoint.star_eq] using tpStarZero h
    rw [mul_sub, ← mul_assoc, tpSupF, sub_eq_zero] at hh'
    exact hh'
  have hRB (i : I) : R*B.col i=0 := by
    have hh := (tpSupA hA F.col (star (B.col i))).mpr (by intro j; simpa only [star_star] using tpStarZero (hFB j i))
    have H := tpStarZero hh
    change star R*star (star (B.col i))=0 at H
    simpa only [star_star,hR.isSelfAdjoint.star_eq] using H
  let K := R*S*R
  let L := R*J*S*R
  have hKdiag (i : I) : K*F.col i=F.col i*d := by
    rw [show K=R*S*R from rfl, mul_assoc (R*S), hRF, mul_assoc R S, hSF, ← mul_assoc]
    simp only [v, mul_add, ← mul_assoc R, hRF, hRB, zero_mul, add_zero]
  have hJF (i : I) : J*F.col i=B.col i := by
    rw [← hJB i,← mul_assoc,hJJ,one_mul]
  have hJv (i : I) : R*(J*v i)=F.col i*t := by
    simp only [v,mul_add,← mul_assoc J,hJF,hJB,hRB,zero_add,← mul_assoc R,hRF]
  have hLdiag (i : I) : L*F.col i=F.col i*c := by
    calc
      _=R*(J*(S*F.col i)) := by
        dsimp only [L]; simp only [mul_assoc,hRF]
      _=(R*(J*v i))*d := by rw [hSF]; noncomm_ring
      _=_ := by simp only [hJv,c,mul_assoc]
  have h₁ := tpDiagGraph hA F o a hG hg hd hEd
    (K := K) (by change R*K=K; simp only [K,← mul_assoc,hR.isIdempotentElem.eq])
    (by dsimp [K]; rw [mul_assoc (R*S), hR.isIdempotentElem.eq]) hKdiag hcomm
  have h₂ := tpDiagGraph hA F o a hG hg hc hEc
    (K := L) (by change R*L=L; simp only [L,← mul_assoc,hR.isIdempotentElem.eq])
    (by dsimp [L]; rw [mul_assoc (R*J*S), hR.isIdempotentElem.eq]) hLdiag hcommC
  let k := star (F.col o)*G*F.col o
  have hke : k*e=k := by dsimp [k]; rw [mul_assoc, F.right]
  have hteK : (t*k)*e=t*k := by rw [mul_assoc, hke]
  have hket : (k*t)*e=k*t := by rw [mul_assoc, hte']
  have hh : (k*t)*d=(t*k)*d := by
    rw [mul_assoc k, ← show c=t*d from rfl, h₂.eq, show c=t*d from rfl, mul_assoc t, ← h₁.eq, ← mul_assoc]
  have h := congrArg (· * (e+t*t)) hh
  change k*t=t*k
  simpa only [mul_assoc,hdInv.1,hke,hte'] using h
private theorem tpCoordFix {e : A} {I : Type*} (F : TPFrame e I)
    (he : IsStarProjection e) (i : I) (x : A) :
    e*(star (F.col i)*x)=star (F.col i)*x := by
  rw [← mul_assoc, transProjection_starFix he (F.right i)]

private theorem tpGeomValue (hA : IsBaerStarRing A) {r t D x : A} (hr : IsStarProjection r)
    (F B : TPFrame r ℕ) (hFB : ∀ i j, star (F.col i)*B.col j=0)
    (hrB : ∀ i, r*B.col i=0)
    (ht : star t=t) (hrt : r*t=t) (hDL : leftProjection hA D=r)
    (hx : tpSup hA F.col*x=x) (hxc : ∀ i, star (F.col i)*x=t^i*D) :
    ∃ G : A, IsStarProjection G ∧ (∀ v, G*v=v ↔ tpSup hA F.col*v=v ∧
      ∀ i, star (F.col i)*v=t^i*(star (F.col 0)*v)) ∧
      star (F.col 0)*G*F.col 0 = r-t*t := by
  let R := tpSup hA F.col
  have hR : IsStarProjection R := tpSupP hA F.col
  let a (i : ℕ) := r*t^i
  have htr := tpStarLeftFix hr hrt ht
  have hrtp (i : ℕ) : Commute r (t^i) := (show Commute r t from hrt.trans htr.symm).pow_right i
  have hae (i : ℕ) : r*a i=a i ∧ a i*r=a i ∧ Commute (a i) t := by
    refine ⟨by dsimp [a]; rw [← mul_assoc, hr.isIdempotentElem.eq], ?_, ?_⟩
    · dsimp [a]
      rw [mul_assoc, ← (hrtp i).eq, ← mul_assoc, hr.isIdempotentElem.eq]
    · exact (show Commute r t from hrt.trans htr.symm).mul_left ((Commute.refl t).pow_left i)
  obtain ⟨G, hG, hg⟩ := tpGraph hA F 0 a
  have hg' (v : A) : G*v=v ↔ R*v=v ∧ ∀ i, star (F.col i)*v=t^i*(star (F.col 0)*v) := by
    rw [hg]
    apply and_congr_right'
    constructor <;> intro H i <;> specialize H i <;> simpa only [a, mul_assoc, (hrtp i).eq, tpCoordFix F hr] using H
  have hRG : R*G=G := ((hg' G).mp hG.isIdempotentElem.eq).1
  let k := star (F.col 0)*G*F.col 0
  have hkt : Commute k t := tpGraph_coeffComm hA F B 0 a hr hG ht hrt (hrB 0) hFB hg hae
  have heq (i : ℕ) : star (F.col i)*G = t^i*(star (F.col 0)*G) := ((hg' G).mp hG.isIdempotentElem.eq).2 i
  let F' := tpSubFrame F Nat.succ Nat.succ_injective
  let R' := tpSup hA F'.col
  let E := F.col 0*star (F.col 0)
  have he : IsStarProjection E := by
    refine ⟨?_, ?_⟩
    · show E*E=E
      calc
        _ = F.col 0*(star (F.col 0)*F.col 0)*star (F.col 0) := by dsimp [E]; noncomm_ring
        _ = _ := by rw [F.diag, F.right]
    · show star E=E
      simp only [E, star_mul, star_star]
  have hR' : IsStarProjection R' := tpSupP hA F'.col
  have hR'R : R*R'=R' := tpSupL hA F'.col (fun i => tpSupF hA F.col (i+1))
  have hRE : R*E=E := by dsimp [E]; rw [← mul_assoc, tpSupF]
  have hEp : E*R'=0 := by
    apply (tpSupA hA F'.col E).mpr
    intro i
    change F.col 0*star (F.col 0)*F.col (i+1)=0
    rw [mul_assoc, F.cross _ _ (by omega), mul_zero]
  have hEp' : R'*E=0 := by
    simpa only [he.isSelfAdjoint.star_eq, hR'.isSelfAdjoint.star_eq] using tpStarZero hEp
  have hsum : E+R'=R := by
    apply tpSup_ext hA F.col (by
      rw [add_mul, transProjection_monoFixed he hR hRE, transProjection_monoFixed hR' hR hR'R])
      hR.isIdempotentElem.eq
    intro i
    cases i with
    | zero =>
      rw [add_mul, tpSupF]
      have hR0 : R'*F.col 0=0 := by
        have h₁ : E*F.col 0=F.col 0 := by dsimp [E]; rw [mul_assoc, F.diag, F.right]
        rw [← h₁, ← mul_assoc, hEp', zero_mul]
      rw [hR0, add_zero]
      dsimp [E]
      rw [mul_assoc, F.diag, F.right]
    | succ i =>
      have h₁ : R'*F.col (i+1)=F.col (i+1) := tpSupF hA F'.col i
      rw [add_mul, tpSupF, h₁]
      simp only [E, mul_assoc, F.cross 0 (i+1) (by omega), mul_zero, zero_add]
  have hBF' (i j : ℕ) : star (B.col i)*F'.col j=0 := by
    change star (B.col i)*F.col (j+1)=0
    simpa only [star_star] using tpStarZero (hFB (j+1) i)
  obtain ⟨J, hJ, hJ', hJF, _⟩ := tpPack hA F.col F'.col B.col (tpMatchGram F F')
    (tpMatchGram F B) hFB hBF'
  let S := J*R
  have hSS : S*star S=R' := by
    dsimp [S]
    rw [star_mul, hR.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc J R R, hR.isIdempotentElem.eq]
    exact tpMoveSupport hA F.col F'.col hJ hJF
  have hSR : S*R=S := by dsimp [S]; rw [mul_assoc, hR.isIdempotentElem.eq]
  have hSu (i : ℕ) : S*F.col i=F.col (i+1) := by
    rw [show S=J*R from rfl, mul_assoc, tpSupF]
    exact hJF i
  let c := G*F.col 0
  have hRc : R*c=c := by dsimp [c]; rw [← mul_assoc, hRG]
  have hSc : star S*c=c*t := by
    apply tpSup_ext_star hA F.col
    · rw [← mul_assoc, transProjection_starFix hR hSR]
    · rw [← mul_assoc, hRc]
    · intro i
      have hh : star (F.col i)*star S=star (F.col (i+1)) := by
        simpa only [star_mul] using congrArg star (hSu i)
      rw [← mul_assoc, hh]
      change star (F.col (i+1))*(G*F.col 0)=star (F.col i)*(G*F.col 0*t)
      rw [← mul_assoc (star (F.col (i+1))), heq (i+1), mul_assoc,
        ← mul_assoc (star (F.col i)), ← mul_assoc (star (F.col i)), heq i, mul_assoc (t^i)]
      change t^(i+1)*k=t^i*k*t
      simp only [pow_succ, mul_assoc, ← hkt.eq]
  have hcc : star c*c=k := by
    calc
      _ = star (F.col 0)*(G*G)*F.col 0 := by
        dsimp [c]; rw [star_mul, hG.isSelfAdjoint.star_eq]; noncomm_ring
      _ = _ := by rw [hG.isIdempotentElem.eq]
  have hck : star (F.col 0)*c=k := by dsimp [c,k]; rw [mul_assoc]
  have hks : star k=k := by simp only [k, star_mul, star_star, hG.isSelfAdjoint.star_eq, mul_assoc]
  have hGram : k=k*k+t*k*t := by
    calc
      k = star c*R*c := by rw [mul_assoc, hRc, hcc]
      _ = star (star (F.col 0)*c)*(star (F.col 0)*c)+star (star S*c)*(star S*c) := by
        rw [← hsum,← hSS]
        simp only [star_mul,star_star]
        dsimp only [E]
        noncomm_ring
      _ = _ := by
        rw [hck,hks,hSc]
        have HH : star (c*t)*(c*t) = t*(star c*c)*t := by rw [star_mul,ht]; noncomm_ring
        rw [HH,hcc]
  have hDx : star (F.col 0)*x=D := by rw [hxc 0, pow_zero, one_mul]
  have hGx : G*x=x := (hg' _).mpr ⟨hx, fun i => by rw [hDx, hxc]⟩
  have hreg (a : A) (ha : a*r=a) (hak : a*k=0) : a=0 := by
    have hh : star (c*star a)*(c*star a)=0 := by
      calc
        _ = a*(star c*c)*star a := by rw [star_mul, star_star]; noncomm_ring
        _ = 0 := by rw [hcc,hak,zero_mul]
    have hz := transProjection_star_mul_zero hA hh
    have hza : a*star (F.col 0)*G=0 := by
      simpa only [c, star_mul, star_star, hG.isSelfAdjoint.star_eq, star_zero, ← mul_assoc] using congrArg star hz
    have haz : a*D=0 := by rw [← hDx, ← hGx, ← mul_assoc, ← mul_assoc, hza, zero_mul]
    have hh' := ((transProjection_left hA D).2 a).mp haz
    rwa [hDL, ha] at hh'
  refine ⟨G,hG,hg',?_⟩
  apply sub_eq_zero.mp
  apply hreg
  · have hkr : k*r=k := by dsimp [k]; rw [mul_assoc, F.right]
    rw [sub_mul, sub_mul, hkr, hr.isIdempotentElem.eq, mul_assoc t t r, htr]
  · have hrk : r*k=k := by
      dsimp [k]
      simp only [← mul_assoc, transProjection_starFix hr (F.right 0)]
    rw [sub_mul,sub_eq_zero,sub_mul,hrk,mul_assoc t t k,← hkt.eq,← mul_assoc t k t]
    calc
      k*k = k*k+t*k*t-t*k*t := by abel
      _ = k-t*k*t := by rw [← hGram]
private theorem TPFrame.support {e : A} {I : Type*} (F : TPFrame e I)
    (_he : IsStarProjection e) (i : I) : IsStarProjection (F.col i*star (F.col i)) := by
  refine ⟨?_, ?_⟩
  · show F.col i*star (F.col i)*(F.col i*star (F.col i)) = _
    calc
      _ = F.col i*(star (F.col i)*F.col i)*star (F.col i) := by noncomm_ring
      _ = _ := by rw [F.diag, F.right]
  · show star (F.col i*star (F.col i)) = _
    simp only [star_mul, star_star]

private theorem tpIndexedSpan (hA : IsBaerStarRing A) {e : A} {I J : Type*}
    (F : TPFrame e I) (f : J → I) (i : I) [Decidable (i ∈ Set.range f)] :
    tpSup hA (fun j => F.col (f j))*F.col i =
      if i ∈ Set.range f then F.col i else 0 := by
  classical
  by_cases h : i ∈ Set.range f
  · rw [if_pos h]
    obtain ⟨j,rfl⟩ := h
    exact tpSupF hA _ j
  · rw [if_neg h]
    have hh := (tpSupA hA (fun j => F.col (f j)) (star (F.col i))).mpr
      (fun j => F.cross i (f j) (fun hh => h ⟨j, hh.symm⟩))
    simpa only [star_star, (tpSupP hA (fun j => F.col (f j))).isSelfAdjoint.star_eq]
      using tpStarZero hh

private theorem tpGraphSwap (hA : IsBaerStarRing A) {e g h : A} {I : Type*}
    (F H : TPFrame e I) (o : I) (a : I → A)
    (hF : IsStarProjection g) (hH : IsStarProjection h)
    (hg : ∀ x, g*x=x ↔ tpSup hA F.col*x=x ∧ ∀ i, star (F.col i)*x=a i*(star (F.col o)*x))
    (hh : ∀ x, h*x=x ↔ tpSup hA H.col*x=x ∧ ∀ i, star (H.col i)*x=a i*(star (H.col o)*x))
    (horth : ∀ i j, star (F.col i)*H.col j=0) :
    star (F.col o)*g*F.col o=star (H.col o)*h*H.col o := by
  obtain ⟨J, hJ, hJJ, hJF, hJH⟩ := tpSwap hA F.col H.col (tpMatchGram F H) horth
  have hm := tpMoveSupport hA F.col H.col (V := J) (by rw [hJ,hJJ]) hJF
  rw [hJ] at hm
  have hJp : IsStarProjection (J*g*J) := by
    have H := tpConjugateProj hF (u := J) (by rw [hJ,hJJ])
    rwa [hJ] at H
  have hJr (b x : A) : (J*b*J)*x=x ↔ b*(J*x)=J*x := by
    constructor
    · intro hx
      have hh := congrArg (J*·) hx
      simpa only [← mul_assoc, hJJ, one_mul, mul_one] using hh
    · intro hx
      have hh := congrArg (J*·) hx
      simpa only [← mul_assoc, hJJ, one_mul] using hh
  have hc : J*g*J=h := by
    apply tpGraph_uniq hJp hH
    intro x
    rw [hJr, hg, hh, ← hm, hJr]
    have H₁ (i : I) : star (F.col i)*J=star (H.col i) := by
      simpa only [star_mul, hJ] using congrArg star (hJF i)
    simp only [← mul_assoc, H₁]
  have H (i : I) : star (F.col i)*J=star (H.col i) := by
    simpa only [star_mul, hJ] using congrArg star (hJF i)
  rw [← hc, ← H o, ← hJF o]
  symm
  calc
    _ = star (F.col o)*(J*J)*g*(J*J)*F.col o := by noncomm_ring
    _ = _ := by rw [hJJ,mul_one,mul_one]

private theorem tpGraphEntry (hA : IsBaerStarRing A) {e g : A} {I : Type*}
    (F : TPFrame e I) (o : I) (a : I → A) (hg : IsStarProjection g)
    (hg₀ : ∀ x, g*x=x ↔ tpSup hA F.col*x=x ∧ ∀ i, star (F.col i)*x=a i*(star (F.col o)*x))
    (i j : I) :
    star (F.col i)*g*F.col j = a i*(star (F.col o)*g*F.col o)*star (a j) := by
  have h := tpGraph_equation hA F o a hg hg₀
  have hh : g*F.col j = g*F.col o*star (a j) := by
    simpa only [star_mul, star_star, hg.isSelfAdjoint.star_eq, mul_assoc] using congrArg star (h j)
  calc
    _ = a i*(star (F.col o)*(g*F.col j)) := by rw [h i, mul_assoc, mul_assoc]
    _ = _ := by rw [hh]; noncomm_ring

private theorem tpFiberAction (hA : IsBaerStarRing A) {J : Type*}
    (g S : J → A) (hg : ∀ j, IsStarProjection (g j))
    (hs : ∀ j, IsStarProjection (S j)) (hgs : ∀ j, S j*g j=g j)
    (hS : ∀ i j, i ≠ j → S i*S j=0) (i : J) :
    tpSup hA g*S i = g i := by
  let L := tpSup hA g
  have h : (S i-g i)*L=0 := (tpSupA hA g _).mpr (by
    intro j
    rw [sub_mul]
    by_cases hij : i=j
    · subst j
      rw [hgs, (hg i).isIdempotentElem.eq, sub_self]
    · have h₁ : S i*g j=0 := by
        calc
          _ = S i*(S j*g j) := by rw [hgs]
          _ = 0 := by rw [← mul_assoc, hS _ _ hij, zero_mul]
      have h₂ : g i*g j=0 := by
        calc
          _ = (g i*S i)*g j := by rw [transProjection_monoFixed (hg i) (hs i) (hgs i)]
          _ = 0 := by rw [mul_assoc, h₁, mul_zero]
      rw [h₁,h₂,sub_self])
  have hh : L*(S i-g i)=0 := by
    have hLs : star L=L := (tpSupP hA g).isSelfAdjoint.star_eq
    simpa only [star_mul, star_sub, hLs,
      (hs i).isSelfAdjoint.star_eq, (hg i).isSelfAdjoint.star_eq] using tpStarZero h
  rwa [mul_sub, tpSupF, sub_eq_zero] at hh

private theorem tpGraphTensor (hA : IsBaerStarRing A) {e G : A} {I : Type*}
    (F : TPFrame e I) (W : TPFrame e (I×I)) (o : I) (a : I → A)
    (he : IsStarProjection e) (hG : IsStarProjection G)
    (hg : ∀ x, G*x=x ↔ tpSup hA F.col*x=x ∧ ∀ i, star (F.col i)*x=a i*(star (F.col o)*x))
    (hFW : ∀ i j, star (F.col i)*W.col j=0)
    (hae : ∀ i, e*a i=a i ∧ a i*e=a i) (h0 : a o=e)
    (hstar : ∀ i, star (a i)=a i)
    (ha : ∀ i j, Commute (a i) (a j))
    (hk : ∀ i, Commute (star (F.col o)*G*F.col o) (a i)) :
    ∃ H, IsStarProjection H ∧ (∀ x, H*x=x ↔ tpSup hA W.col*x=x ∧
      ∀ i : I×I, star (W.col i)*x=(a i.1*a i.2)*(star (W.col (o,o))*x)) ∧
      star (W.col (o,o))*H*W.col (o,o)=(star (F.col o)*G*F.col o)^2 := by
  classical
  let R := tpSup hA W.col
  have hR : IsStarProjection R := tpSupP hA W.col
  let row (i : I) := tpSubFrame W (fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)
  let col (j : I) := tpSubFrame W (fun i => (i,j)) (fun _ _ h => congrArg Prod.fst h)
  let B i := tpSup hA (row i).col
  let C j := tpSup hA (col j).col
  have hB (i : I) : IsStarProjection (B i) := tpSupP hA _
  have hC (j : I) : IsStarProjection (C j) := tpSupP hA _
  have hBR (i : I) : R*B i=B i := tpSupL hA _ (fun j => tpSupF hA W.col (i,j))
  have hCR (j : I) : R*C j=C j := tpSupL hA _ (fun i => tpSupF hA W.col (i,j))
  have hBr (i k l : I) : B i*W.col (k,l)=if k=i then W.col (k,l) else 0 := by
    have hh := tpIndexedSpan hA W (fun j => (i,j)) (k,l)
    have h : (k,l) ∈ Set.range (fun j => (i,j)) ↔ k=i := by
      constructor
      · rintro ⟨j,h⟩; exact (congrArg Prod.fst h).symm
      · rintro rfl; exact ⟨l,rfl⟩
    rw [h] at hh
    exact hh
  have hCr (j k l : I) : C j*W.col (k,l)=if l=j then W.col (k,l) else 0 := by
    have hh := tpIndexedSpan hA W (fun i => (i,j)) (k,l)
    have h : (k,l) ∈ Set.range (fun i => (i,j)) ↔ l=j := by
      constructor
      · rintro ⟨i,h⟩; exact (congrArg Prod.snd h).symm
      · rintro rfl; exact ⟨k,rfl⟩
    rw [h] at hh
    exact hh
  have hoB (i j : I) (h : i ≠ j) : B i*B j=0 :=
    tpSup_cross hA (row i).col (row j).col (fun k l => W.cross (i,k) (j,l)
      (fun H => h (congrArg Prod.fst H)))
  have hoC (i j : I) (h : i ≠ j) : C i*C j=0 :=
    tpSup_cross hA (col i).col (col j).col (fun k l => W.cross (k,i) (l,j)
      (fun H => h (congrArg Prod.snd H)))
  have hBC (i j : I) : B i*C j=W.col (i,j)*star (W.col (i,j)) := by
    apply tpSup_ext hA W.col
    · rw [mul_assoc, transProjection_monoFixed (hC j) hR (hCR j)]
    · rw [mul_assoc, transProjection_fixStar hR (tpSupF hA W.col (i,j))]
    · rintro ⟨k,l⟩
      rw [mul_assoc, hCr]
      by_cases hl : l=j
      · subst l
        rw [if_pos rfl, hBr]
        by_cases hk' : k=i
        · subst k
          rw [if_pos rfl, mul_assoc, W.diag, W.right]
        · rw [if_neg hk', mul_assoc, W.cross _ _ (fun h => hk' (congrArg Prod.fst h).symm), mul_zero]
      · rw [if_neg hl, mul_zero, mul_assoc, W.cross _ _ (fun h => hl (congrArg Prod.snd h).symm), mul_zero]
  have hCB (i j : I) : C j*B i=W.col (i,j)*star (W.col (i,j)) := by
    simpa only [star_mul, star_star, (hB i).isSelfAdjoint.star_eq, (hC j).isSelfAdjoint.star_eq]
      using congrArg star (hBC i j)
  choose P hP hPg using fun i => tpGraph hA (row i) o a
  choose Q hQ hQg using fun j => tpGraph hA (col j) o a
  let p := tpSup hA P
  let q := tpSup hA Q
  have hp : IsStarProjection p := tpSupP hA P
  have hq : IsStarProjection q := tpSupP hA Q
  have hPB (i : I) : B i*P i=P i := tpGraph_span hA (row i) o a (hP i) (hPg i)
  have hQC (j : I) : C j*Q j=Q j := tpGraph_span hA (col j) o a (hQ j) (hQg j)
  have hpR : R*p=p := tpSupL hA P (fun i => by rw [← hPB i, ← mul_assoc, hBR, hPB])
  have hqR : R*q=q := tpSupL hA Q (fun j => by rw [← hQC j, ← mul_assoc, hCR, hQC])
  have hpB (i : I) : p*B i=P i := tpFiberAction hA P B hP hB hPB hoB i
  have hqC (j : I) : q*C j=Q j := tpFiberAction hA Q C hQ hC hQC hoC j
  have hBp (i : I) : B i*p=P i := by
    simpa only [star_mul,(hB i).isSelfAdjoint.star_eq,hp.isSelfAdjoint.star_eq,(hP i).isSelfAdjoint.star_eq]
      using congrArg star (hpB i)
  have hCq (j : I) : C j*q=Q j := by
    simpa only [star_mul,(hC j).isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq,(hQ j).isSelfAdjoint.star_eq]
      using congrArg star (hqC j)
  have hBf (i j : I) : B i*W.col (i,j)=W.col (i,j) := tpSupF hA _ j
  have hCf (i j : I) : C j*W.col (i,j)=W.col (i,j) := tpSupF hA _ i
  let k := star (F.col o)*G*F.col o
  have hPentry (i j l : I) : star (W.col (i,j))*P i*W.col (i,l)=a j*k*a l := by
    have hh := tpGraphSwap hA F (row i) o a hG (hP i) hg (hPg i) (fun j l => hFW j (i,l))
    have hj := tpGraphEntry hA (row i) o a (hP i) (hPg i) j l
    change star (W.col (i,j))*P i*W.col (i,l)=a j*(star (W.col (i,o))*P i*W.col (i,o))*star (a l) at hj
    change k=star (W.col (i,o))*P i*W.col (i,o) at hh
    rw [← hh, hstar] at hj
    exact hj
  have hQentry (i j l : I) : star (W.col (j,i))*Q i*W.col (l,i)=a j*k*a l := by
    have hh := tpGraphSwap hA F (col i) o a hG (hQ i) hg (hQg i) (fun j l => hFW j (l,i))
    have hj := tpGraphEntry hA (col i) o a (hQ i) (hQg i) j l
    change star (W.col (j,i))*Q i*W.col (l,i)=a j*(star (W.col (o,i))*Q i*W.col (o,i))*star (a l) at hj
    change k=star (W.col (o,i))*Q i*W.col (o,i) at hh
    rw [← hh, hstar] at hj
    exact hj
  have hpm (i j : I) : star (W.col (i,j))*p=star (W.col (i,j))*P i := by
    have hh := transProjection_fixStar (hB i) (hBf i j)
    calc
      _ = (star (W.col (i,j))*B i)*p := by rw [hh]
      _ = _ := by rw [mul_assoc, hBp]
  have hqm (i j : I) : star (W.col (i,j))*q=star (W.col (i,j))*Q j := by
    have hh := transProjection_fixStar (hC j) (hCf i j)
    calc
      _ = (star (W.col (i,j))*C j)*q := by rw [hh]
      _ = _ := by rw [mul_assoc, hCq]
  have hpq (i j k' l : I) :
      star (W.col (i,j))*(p*q)*W.col (k',l)=(a j*k*a l)*(a i*k*a k') := by
    have hh : q*W.col (k',l)=Q l*W.col (k',l) := by
      calc
        _=q*(C l*W.col (k',l)) := by rw [hCf]
        _=_ := by rw [← mul_assoc,hqC]
    calc
      _ = star (W.col (i,j))*p*(q*W.col (k',l)) := by noncomm_ring
      _ = star (W.col (i,j))*P i*(B i*C l)*(Q l*W.col (k',l)) := by
        rw [hpm,hh]
        symm
        calc
          _ = star (W.col (i,j))*(P i*B i)*((C l*Q l)*W.col (k',l)) := by noncomm_ring
          _ = _ := by rw [transProjection_monoFixed (hP i) (hB i) (hPB i),hQC]
      _ = _ := by
        rw [hBC]
        calc
          _ = (star (W.col (i,j))*P i*W.col (i,l))*(star (W.col (i,l))*Q l*W.col (k',l)) := by noncomm_ring
          _ = _ := by rw [hPentry, hQentry]
  have hqp (i j k' l : I) :
      star (W.col (i,j))*(q*p)*W.col (k',l)=(a i*k*a k')*(a j*k*a l) := by
    have hh : p*W.col (k',l)=P k'*W.col (k',l) := by
      calc
        _=p*(B k'*W.col (k',l)) := by rw [hBf]
        _=_ := by rw [← mul_assoc,hpB]
    calc
      _ = star (W.col (i,j))*q*(p*W.col (k',l)) := by noncomm_ring
      _ = star (W.col (i,j))*Q j*(C j*B k')*(P k'*W.col (k',l)) := by
        rw [hqm,hh]
        symm
        calc
          _ = star (W.col (i,j))*(Q j*C j)*((B k'*P k')*W.col (k',l)) := by noncomm_ring
          _ = _ := by rw [transProjection_monoFixed (hQ j) (hC j) (hQC j),hPB]
      _ = _ := by
        rw [hCB]
        calc
          _ = (star (W.col (i,j))*Q j*W.col (k',j))*(star (W.col (k',j))*P k'*W.col (k',l)) := by noncomm_ring
          _ = _ := by rw [hQentry, hPentry]
  have hcomm : p*q=q*p := by
    apply tpSup_ext hA W.col
    · rw [mul_assoc, transProjection_monoFixed hq hR hqR]
    · rw [mul_assoc, transProjection_monoFixed hp hR hpR]
    · rintro ⟨i,j⟩
      apply tpSup_ext_star hA W.col
      · rw [← mul_assoc, ← mul_assoc, hpR]
      · rw [← mul_assoc, ← mul_assoc, hqR]
      · rintro ⟨k',l⟩
        rw [← mul_assoc (star (W.col (k',l))) (p*q), ← mul_assoc (star (W.col (k',l))) (q*p), hpq, hqp]
        have hc (v w : I) (x : I) :
            Commute (a v*k*a w) (a x) :=
          (((ha v x).mul_left (hk x)).mul_left (ha w x))
        have hd (v w : I) :
            Commute (a v*k*a w) k :=
          (((hk v).symm.mul_left (Commute.refl k)).mul_left (hk w).symm)
        exact (((hc l j k').mul_right (hd l j)).mul_right (hc l j i)).eq
  have hproj : IsStarProjection (p*q) := by
    refine ⟨?_, ?_⟩
    · show (p*q)*(p*q)=p*q
      calc
        _ = p*(q*p)*q := by noncomm_ring
        _ = p*(p*q)*q := by rw [← hcomm]
        _ = p*p*(q*q) := by noncomm_ring
        _ = _ := by rw [hp.isIdempotentElem.eq,hq.isIdempotentElem.eq]
    · show star (p*q)=p*q
      rw [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq,hcomm]
  have hfix (x : A) : p*q*x=x ↔ p*x=x ∧ q*x=x := by
    constructor
    · intro hh
      refine ⟨?_,?_⟩
      · calc
          p*x=p*(p*q*x) := by rw [hh]
          _=x := by rw [← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq, hh]
      · calc
          q*x=q*(p*q*x) := by rw [hh]
          _=x := by rw [← mul_assoc, ← mul_assoc, ← hcomm, mul_assoc p q q, hq.isIdempotentElem.eq, hh]
    · rintro ⟨hp',hq'⟩; rw [mul_assoc,hq',hp']
  have hpEq (x : A) : p*x=x ↔ R*x=x ∧ ∀ i j, star (W.col (i,j))*x=a j*(star (W.col (i,o))*x) := by
    constructor
    · intro hx
      refine ⟨by rw [← hx, ← mul_assoc, hpR],?_⟩
      intro i j
      have hh := tpGraph_equation hA (row i) o a (hP i) (hPg i) j
      change star (W.col (i,j))*P i=a j*(star (W.col (i,o))*P i) at hh
      rw [← hx, ← mul_assoc, hpm, hh, mul_assoc, ← hpm, mul_assoc, hx]
    · rintro ⟨hx,H⟩
      apply tpSup_ext_star hA W.col (by rw [← mul_assoc, hpR]) hx
      rintro ⟨i,j⟩
      have hp' : P i*(B i*x)=B i*x := (hPg i _).mpr ⟨by
          rw [← mul_assoc,(hB i).isIdempotentElem.eq], fun j => by
          change star (W.col (i,j))*(B i*x)=a j*(star (W.col (i,o))*(B i*x))
          simp only [← mul_assoc, transProjection_fixStar (hB i) (hBf i j),
            transProjection_fixStar (hB i) (hBf i o), H i j]⟩
      calc
        _ = star (W.col (i,j))*(P i*x) := by simp only [← mul_assoc,hpm]
        _ = star (W.col (i,j))*(P i*(B i*x)) := by
          rw [← mul_assoc (P i),transProjection_monoFixed (hP i) (hB i) (hPB i)]
        _ = _ := by
          rw [hp',← mul_assoc,transProjection_fixStar (hB i) (hBf i j)]
  have hqEq (x : A) : q*x=x ↔ R*x=x ∧ ∀ i j, star (W.col (i,j))*x=a i*(star (W.col (o,j))*x) := by
    constructor
    · intro hx
      refine ⟨by rw [← hx, ← mul_assoc, hqR],?_⟩
      intro i j
      have hh := tpGraph_equation hA (col j) o a (hQ j) (hQg j) i
      change star (W.col (i,j))*Q j=a i*(star (W.col (o,j))*Q j) at hh
      rw [← hx, ← mul_assoc, hqm, hh, mul_assoc, ← hqm, mul_assoc, hx]
    · rintro ⟨hx,H⟩
      apply tpSup_ext_star hA W.col (by rw [← mul_assoc, hqR]) hx
      rintro ⟨i,j⟩
      have hq' : Q j*(C j*x)=C j*x := (hQg j _).mpr ⟨by
          rw [← mul_assoc,(hC j).isIdempotentElem.eq], fun i => by
          change star (W.col (i,j))*(C j*x)=a i*(star (W.col (o,j))*(C j*x))
          simp only [← mul_assoc, transProjection_fixStar (hC j) (hCf i j),
            transProjection_fixStar (hC j) (hCf o j), H i j]⟩
      calc
        _ = star (W.col (i,j))*(Q j*x) := by simp only [← mul_assoc,hqm]
        _ = star (W.col (i,j))*(Q j*(C j*x)) := by
          rw [← mul_assoc (Q j),transProjection_monoFixed (hQ j) (hC j) (hQC j)]
        _ = _ := by
          rw [hq',← mul_assoc,transProjection_fixStar (hC j) (hCf i j)]
  refine ⟨p*q,hproj,?_ ,?_⟩
  · intro x
    rw [hfix,hpEq,hqEq]
    constructor
    · rintro ⟨⟨hx,hp'⟩,_,hq'⟩
      exact ⟨hx,fun ⟨i,j⟩ => by rw [hq' i j,hp' o j, ← mul_assoc]⟩
    · rintro ⟨hx,H⟩
      refine ⟨⟨hx,?_⟩, hx,?_⟩
      · intro i j
        have hf := H (i,o)
        change star (W.col (i,o))*x=(a i*a o)*(star (W.col (o,o))*x) at hf
        rw [h0,(hae i).2] at hf
        change star (W.col (i,j))*x=a j*(star (W.col (i,o))*x)
        have hh := H (i,j)
        change star (W.col (i,j))*x=(a i*a j)*(star (W.col (o,o))*x) at hh
        rw [hh,hf,← mul_assoc (a j) (a i),(ha j i).eq]
      · intro i j
        have hf := H (o,j)
        change star (W.col (o,j))*x=(a o*a j)*(star (W.col (o,o))*x) at hf
        rw [h0,(hae j).1] at hf
        change star (W.col (i,j))*x=a i*(star (W.col (o,j))*x)
        rw [H (i,j),hf,mul_assoc]
  · change star (W.col (o,o))*(p*q)*W.col (o,o)=k^2
    have he₁ : e*k=k := by dsimp [k]; simp only [← mul_assoc, transProjection_starFix he (F.right o)]
    have he₂ : k*e=k := by dsimp [k]; rw [mul_assoc, F.right]
    rw [hpq,h0,he₁,he₂,pow_two]
private abbrev TPIndex := (n : ℕ) × Fin (Nat.centralBinom n)

private def tpOrigin : TPIndex := ⟨0,⟨0,by decide⟩⟩

private def tpDegree (i : TPIndex×TPIndex) : ℕ := i.1.1+i.2.1

private def tpBinFiber (k : ℕ×ℕ) : Finset (TPIndex×TPIndex) :=
  Finset.univ.map
    ({ toFun := fun (ij : Fin (Nat.centralBinom k.1) × Fin (Nat.centralBinom k.2)) =>
         (⟨k.1,ij.1⟩,⟨k.2,ij.2⟩)
       inj' := by
         intro a b h
         obtain ⟨i,j⟩ := a
         obtain ⟨i',j'⟩ := b
         have h₁ := congrArg (fun x : TPIndex×TPIndex => x.1.2.val) h
         have h₂ := congrArg (fun x : TPIndex×TPIndex => x.2.2.val) h
         exact Prod.ext (Fin.ext h₁) (Fin.ext h₂) })

private theorem tpBinFiber_mem (i : TPIndex×TPIndex) (j : ℕ×ℕ) :
    i∈tpBinFiber j ↔ i.1.1=j.1 ∧ i.2.1=j.2 := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,_,hh⟩ := Finset.mem_map.mp h
    exact ⟨(congrArg (fun x : TPIndex×TPIndex => x.1.1) hh).symm,
      (congrArg (fun x : TPIndex×TPIndex => x.2.1) hh).symm⟩
  · obtain ⟨⟨a,ai⟩,⟨b,bi⟩⟩ := i
    obtain ⟨m,n⟩ := j
    rintro ⟨ha,hb⟩
    change a=m at ha
    change b=n at hb
    subst m
    subst n
    exact Finset.mem_map.mpr ⟨(ai,bi),Finset.mem_univ _,rfl⟩

private def tpBinBlock (n : ℕ) : Finset (TPIndex×TPIndex) :=
  (Finset.HasAntidiagonal.antidiagonal n).biUnion tpBinFiber

private theorem tpBinBlock_mem (i : TPIndex×TPIndex) (n : ℕ) :
    i ∈ tpBinBlock n ↔ tpDegree i=n := by
  rw [tpBinBlock,Finset.mem_biUnion]
  constructor
  · rintro ⟨j,hj,hi⟩
    rw [tpBinFiber_mem] at hi
    exact (congrArg₂ (·+·) hi.1 hi.2).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hj)
  · intro hi
    exact ⟨(i.1.1,i.2.1),Finset.HasAntidiagonal.mem_antidiagonal.mpr hi,(tpBinFiber_mem _ _).mpr ⟨rfl,rfl⟩⟩

private theorem tpBinBlock_card (n : ℕ) : (tpBinBlock n).card=4^n := by
  rw [tpBinBlock, Finset.card_biUnion]
  · trans (∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, i.1.centralBinom*i.2.centralBinom)
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [tpBinFiber, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    · exact tpBinomCount n
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    rw [tpBinFiber_mem] at hxi hxj
    exact hij (Prod.ext (hxi.1.symm.trans hxj.1) (hxi.2.symm.trans hxj.2))

private theorem tpBlockZero : tpBinBlock 0 = {(tpOrigin,tpOrigin)} := by
  ext i
  rw [tpBinBlock_mem,Finset.mem_singleton]
  constructor
  · rcases i with ⟨⟨a,ua⟩,⟨b,ub⟩⟩
    simp only [tpDegree] at *
    intro h
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    subst a
    subst b
    congr 2
    all_goals apply Fin.ext
    · have h := ua.isLt
      change ua.val<1 at h
      change ua.val=0
      omega
    · have h := ub.isLt
      change ub.val<1 at h
      change ub.val=0
      omega
  · rintro rfl
    rfl

private theorem tpCornerPow_spec {r d : A} (hr : IsStarProjection r)
    (hd : r*d=d) (hd' : d*r=d) (hs : star d=d) :
    let a (n : ℕ) := r*d^n
    (∀ n, r*a n=a n ∧ a n*r=a n ∧ star (a n)=a n) ∧
    (∀ n m, a n*a m=a (n+m)) ∧ a 0=r := by

  let a (n : ℕ) := r*d^n
  have hc : Commute r d := hd.trans hd'.symm
  have hm (n m : ℕ) : a n*a m=a (n+m) := by
    dsimp [a]
    rw [← mul_assoc (r*d^n) r, mul_assoc r (d^n) r, ← (hc.pow_right n).eq,
      ← mul_assoc r r,hr.isIdempotentElem.eq,mul_assoc,← pow_add]
  refine ⟨fun n => ⟨?_,?_,?_⟩,hm,by simp only [pow_zero,mul_one]⟩
  · dsimp [a]; rw [← mul_assoc,hr.isIdempotentElem.eq]
  · dsimp [a]; rw [mul_assoc, ← (hc.pow_right n).eq,← mul_assoc,hr.isIdempotentElem.eq]
  · simp only [star_mul,star_pow,hs,hr.isSelfAdjoint.star_eq,(hc.pow_right n).eq]

private theorem tpCornerPow_half {r d : A} (hr : IsStarProjection r)
    (hd : r*d=d) (hd' : d*r=d) (hds : star d=d) (hdd : d+d=r) (n : ℕ) :
    2^n • (r*d^n)=r := by
  induction n with
  | zero => simp only [pow_zero,mul_one,one_nsmul]
  | succ n ih =>
    rw [pow_succ (2:ℕ),Nat.mul_two,add_nsmul,← smul_add,pow_succ d,← mul_assoc r (d^n) d,← mul_add,hdd]
    have h := (tpCornerPow_spec hr hd hd' hds).1 n
    rwa [h.2.1]

private theorem tpNsmul_mul {B : Type*} [Ring B] (n : ℕ) (a b : B) :
    n • (a*b) = (n • a)*b := by
  induction n with
  | zero => simp only [zero_nsmul,zero_mul]
  | succ n ih => simp only [succ_nsmul,add_mul,ih]

private theorem tpBinColumns (hA : IsBaerStarRing A) {r d t H G : A}
    (hr : IsStarProjection r) (hd : r*d=d) (hd' : d*r=d) (hds : star d=d)
    (hdd : d+d=r) (ht : r*t=t) (ht' : t*r=t) (hts : star t=t)
    (_hdt : Commute d t)
    (T : TPFrame r (TPIndex×TPIndex)) (F : TPFrame r ℕ)
    (hFT : ∀ i j, star (F.col i)*T.col j=0)
    (hH : IsStarProjection H) (hG : IsStarProjection G)
    (hg : ∀ x, G*x=x ↔ tpSup hA F.col*x=x ∧ ∀ i, star (F.col i)*x=t^i*(star (F.col 0)*x))
    (hh : ∀ x, H*x=x ↔ tpSup hA T.col*x=x ∧
      ∀ i : TPIndex×TPIndex, star (T.col i)*x =
        ((r*d^(tpDegree i))*(r*t^(tpDegree i)))*(star (T.col (tpOrigin,tpOrigin))*x)) :
    star (F.col 0)*G*F.col 0 = star (T.col (tpOrigin,tpOrigin))*H*T.col (tpOrigin,tpOrigin) := by
  classical
  let c (n : ℕ) := r*d^n
  let b (n : ℕ) := r*t^n
  obtain ⟨hc, hcm, hc0⟩ := tpCornerPow_spec hr hd hd' hds
  obtain ⟨hb, hbm, hb0⟩ := tpCornerPow_spec hr ht ht' hts
  change (∀ n, r*c n=c n ∧ c n*r=c n ∧ star (c n)=c n) at hc
  change (∀ n m, c n*c m=c (n+m)) at hcm
  change c 0=r at hc0
  change (∀ n, r*b n=b n ∧ b n*r=b n ∧ star (b n)=b n) at hb
  let v (n : ℕ) := ∑ i ∈ tpBinBlock n, T.col i*c n
  have hvc (n : ℕ) (i : TPIndex×TPIndex) :
      star (T.col i)*v n=if tpDegree i=n then c n else 0 := by
    simp only [v,Finset.mul_sum,T.comp _ _ _ (hc n).1,Finset.sum_ite_eq,
      tpBinBlock_mem]
  have hvr (n : ℕ) : v n*r=v n := by
    simp only [v,Finset.sum_mul,mul_assoc,(hc n).2.1]
  have hvGram (n m : ℕ) :
      star (v n)*v m=if n=m then r else 0 := by
    have hs : star (v n)=∑ i ∈ tpBinBlock n, c n*star (T.col i) := by
      simp only [v,star_sum,star_mul,(hc n).2.2]
    rw [hs,Finset.sum_mul]
    by_cases h : n=m
    · subst m
      simp only [mul_assoc,hvc]
      have hsum : ∑ i ∈ tpBinBlock n, c n*(if tpDegree i=n then c n else 0) =
          ∑ i ∈ tpBinBlock n, c n*c n := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos ((tpBinBlock_mem _ _).mp hi)]
      rw [hsum,hcm,Finset.sum_const,tpBinBlock_card,
        show (4:ℕ)^n=2^(n+n) by rw [pow_add,← mul_pow]; rfl]
      exact tpCornerPow_half hr hd hd' hds hdd (n+n)
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro i hi
      rw [mul_assoc,hvc,if_neg (fun hi' => h (((tpBinBlock_mem _ _).mp hi).symm.trans hi')),mul_zero]
  let V : TPFrame r ℕ := ⟨v,hvr,fun n => by rw [hvGram,if_pos rfl],
    fun n m h => by rw [hvGram,if_neg h]⟩
  have hv0 : v 0=T.col (tpOrigin,tpOrigin) := by
    simp only [v,tpBlockZero,Finset.sum_singleton,hc0,T.right]
  have hOrth (i j : ℕ) : star (F.col i)*V.col j=0 := by
    change star (F.col i)*v j=0
    simp only [v,Finset.mul_sum,← mul_assoc,hFT,zero_mul,Finset.sum_const_zero]
  obtain ⟨J,hJ,hJJ,hJF,hJV⟩ := tpSwap hA F.col V.col (tpMatchGram F V) hOrth
  have hJp : IsStarProjection (J*G*J) := by
    have h := tpConjugateProj hG (u := J) (by rw [hJ,hJJ])
    rwa [hJ] at h
  have hTV : tpSup hA T.col*tpSup hA V.col=tpSup hA V.col := by
    apply tpSupL hA V.col
    intro i
    change tpSup hA T.col*v i=v i
    simp only [v,Finset.mul_sum,← mul_assoc,tpSupF]
  have hMove := tpMoveSupport hA F.col V.col (V := J) (by rw [hJ,hJJ]) hJF
  rw [hJ] at hMove
  have hJS (y : A) : (J*G*J)*y=y ↔ G*(J*y)=J*y := by
    constructor
    · intro hy
      have hh := congrArg (J*·) hy
      simpa only [← mul_assoc,hJJ,one_mul,mul_one] using hh
    · intro hy
      have hh := congrArg (J*·) hy
      simpa only [← mul_assoc,hJJ,one_mul] using hh
  have hGJ (i : ℕ) : star (F.col i)*J=star (v i) := by
    simpa only [star_mul,hJ] using congrArg star (hJF i)
  have heq : J*G*J=H := by
    apply tpGraph_uniq hJp hH
    intro x
    rw [hJS,hg,hh]
    have hcol (i : ℕ) : star (F.col i)*(J*x)=star (v i)*x := by rw [← mul_assoc,hGJ]
    simp only [hcol]
    have hS (x : A) : tpSup hA F.col*(J*x)=J*x ↔ tpSup hA V.col*x=x := by
      rw [← hMove]
      constructor <;> intro H <;> have hh := congrArg (J*·) H
      · simpa only [← mul_assoc,hJJ,one_mul,mul_one] using hh
      · simpa only [← mul_assoc,hJJ,one_mul,mul_one] using hh
    rw [hS,hv0]
    constructor
    · rintro ⟨hx,hx'⟩
      have hxT : tpSup hA T.col*x=x := by rw [← hx,← mul_assoc,hTV]
      refine ⟨hxT,?_⟩
      intro i
      let n := tpDegree i
      have hrow : star (T.col i)*tpSup hA V.col=c n*star (v n) := by
        apply tpSup_ext hA V.col
        · rw [mul_assoc,(tpSupP hA V.col).isIdempotentElem.eq]
        · rw [mul_assoc,transProjection_fixStar (tpSupP hA V.col) (tpSupF hA V.col n)]
        · intro j
          change star (T.col i)*tpSup hA V.col*v j=(c n*star (v n))*v j
          rw [mul_assoc,tpSupF,mul_assoc,hvGram,hvc]
          by_cases H : n=j
          · subst j; rw [if_pos rfl,if_pos rfl,(hc n).2.1]
          · rw [if_neg H,if_neg H,mul_zero]
      have hx'' := hx' n
      change star (v n)*x=t^n*(star (T.col (tpOrigin,tpOrigin))*x) at hx''
      have hxi : star (T.col i)*x=c n*(star (v n)*x) := by
        calc
          _ = (star (T.col i)*tpSup hA V.col)*x := by rw [mul_assoc,hx]
          _ = _ := by rw [hrow,mul_assoc]
      rw [hxi,hx'',← mul_assoc,show c n*(r*t^n)=c n*t^n by rw [← mul_assoc,(hc n).2.1]]
    · rintro ⟨hxT,H⟩
      let a := star (T.col (tpOrigin,tpOrigin))*x
      have hav (n : ℕ) : star (v n)*x=t^n*a := by
        have hvc' := fun i hi => (tpBinBlock_mem i n).mp hi
        have he : ∑ i ∈ tpBinBlock n, c n*(star (T.col i)*x) =
            ∑ i ∈ tpBinBlock n, (c n*c n)*(b n*a) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [H i,hvc' i hi]
          change c n*(c n*b n*a) = _
          noncomm_ring
        have hexp : star (v n)*x=∑ i ∈ tpBinBlock n, c n*(star (T.col i)*x) := by
          simp only [v,star_sum,star_mul,(hc n).2.2,Finset.sum_mul,mul_assoc]
        rw [hexp,he,Finset.sum_const,tpNsmul_mul,hcm,tpBinBlock_card,
          show (4:ℕ)^n=2^(n+n) by rw [pow_add,← mul_pow]; rfl,tpCornerPow_half hr hd hd' hds hdd]
        have ha : r*a=a := tpCoordFix T hr _ x
        rw [← mul_assoc,(hb n).1]
        change (r*t^n)*a=t^n*a
        rw [(show Commute r t from ht.trans ht'.symm).pow_right n |>.eq,mul_assoc,ha]
      refine ⟨?_,hav⟩
      apply tpSup_ext_star hA T.col (by rw [← mul_assoc,hTV]) hxT
      intro i
      let n := tpDegree i
      have hrow : star (T.col i)*tpSup hA V.col=c n*star (v n) := by
        apply tpSup_ext hA V.col
        · rw [mul_assoc,(tpSupP hA V.col).isIdempotentElem.eq]
        · rw [mul_assoc,transProjection_fixStar (tpSupP hA V.col) (tpSupF hA V.col n)]
        · intro j
          change star (T.col i)*tpSup hA V.col*v j=(c n*star (v n))*v j
          rw [mul_assoc,tpSupF,mul_assoc,hvGram,hvc]
          by_cases H : n=j
          · subst j; rw [if_pos rfl,if_pos rfl,(hc n).2.1]
          · rw [if_neg H,if_neg H,mul_zero]
      rw [← mul_assoc,hrow,mul_assoc,hav,H i,mul_assoc,show c n*(r*t^n)=c n*t^n by rw [← mul_assoc,(hc n).2.1]]
      <;> simp only [c,a,mul_assoc]
  have hJF0 : J*F.col 0=v 0 := hJF 0
  rw [← hv0,← heq,← hGJ 0,← hJF0]
  symm
  calc
    _ = star (F.col 0)*(J*J)*G*(J*J)*F.col 0 := by noncomm_ring
    _ = _ := by rw [hJJ,mul_one,mul_one]
private def tpPick {e : A} (F : TPFrame e ℕ) (tag : ℕ) (I : Type*) [Encodable I] :
    TPFrame e I :=
  tpSubFrame F (fun i => Nat.pair tag (Encodable.encode i))
    (fun _ _ h => Encodable.encode_injective (Nat.pair_eq_pair.mp h).2)

private theorem tpPick_orth {e : A} (F : TPFrame e ℕ) {I J : Type*}
    [Encodable I] [Encodable J] (i : I) (j : J) {m n : ℕ} (h : m ≠ n) :
    star ((tpPick F m I).col i)*(tpPick F n J).col j=0 :=
  F.cross _ _ (fun h' => h (Nat.pair_eq_pair.mp h').1)

private theorem tpRootFromGeom (hA : IsBaerStarRing A) {r t D x : A} (hr : IsStarProjection r)
    (F M : TPFrame r ℕ) (hFM : ∀ i j, star (F.col i)*M.col j=0)
    (hrM : ∀ i, r*M.col i=0)
    (ht : star t=t) (hrt : r*t=t) (hDL : leftProjection hA D=r)
    (hx : tpSup hA F.col*x=x) (hxc : ∀ i, star (F.col i)*x=t^i*D) :
    ∃ k : A, star k=k ∧ r*k=k ∧ k*k=r-t*t := by
  let B := tpPick M 0 ℕ
  let U := tpPick M 1 TPIndex
  let V := tpPick M 2 TPIndex
  let T := tpPick M 3 (TPIndex×TPIndex)
  have hF' (i j : ℕ) : star (F.col i)*B.col j=0 := hFM i _
  have hrB (i : ℕ) : r*B.col i=0 := hrM _
  obtain ⟨G,hG,hg,hGe⟩ := tpGeomValue hA hr F B hF' hrB ht hrt hDL hx hxc
  have htr := tpStarLeftFix hr hrt ht
  obtain ⟨d,hd,hd',hds,hdd,hcomm⟩ := tpOneHalf hA hr (M.diag 0) (M.diag 1) (M.right 0) (M.cross 0 1 (by omega))
  let c (n : ℕ) := r*d^n
  let b (n : ℕ) := r*t^n
  let a (i : TPIndex) := c i.1*b i.1
  obtain ⟨hc,hcm,hc0⟩ := tpCornerPow_spec hr hd hd' hds
  obtain ⟨hb,hbm,hb0⟩ := tpCornerPow_spec hr hrt htr ht
  change (∀ n, r*c n=c n ∧ c n*r=c n ∧ star (c n)=c n) at hc
  change (∀ n, r*b n=b n ∧ b n*r=b n ∧ star (b n)=b n) at hb
  change (∀ n m, c n*c m=c (n+m)) at hcm
  change (∀ n m, b n*b m=b (n+m)) at hbm
  change c 0=r at hc0
  change b 0=r at hb0
  have ha (i : TPIndex) : r*a i=a i ∧ a i*r=a i := by
    refine ⟨?_,?_⟩ <;> dsimp only [a]
    · rw [← mul_assoc,(hc _).1]
    · rw [mul_assoc,(hb _).2.1]
  have hcb (n m : ℕ) : Commute (c n) (b m) := by
    have H := hcomm (b m) (hb m).1 (hb m).2.1
    have hR : Commute r (b m) := (hb m).1.trans (hb m).2.1.symm
    exact hR.mul_left (H.pow_left n)
  have hcs (n m : ℕ) : Commute (c n) (c m) :=
    (hcm n m).trans ((congrArg c (Nat.add_comm n m)).trans (hcm m n).symm)
  have hbs (n m : ℕ) : Commute (b n) (b m) :=
    (hbm n m).trans ((congrArg b (Nat.add_comm n m)).trans (hbm m n).symm)
  have hsa (i : TPIndex) : star (a i)=a i := by
    dsimp only [a]; rw [star_mul,(hb _).2.2,(hc _).2.2,(hcb _ _).eq]
  have ha0 : a tpOrigin=r := by
    change c 0*b 0=r
    rw [hc0,hb0,hr.isIdempotentElem.eq]
  have hb1 : b 1=t := by dsimp [b]; rw [pow_one,hrt]
  have hat (i : TPIndex) : Commute (a i) t := by
    have h₁ : Commute (c i.1) t := by simpa only [hb1] using hcb i.1 1
    have h₂ : Commute (b i.1) t := by simpa only [hb1] using hbs i.1 1
    exact h₁.mul_left h₂
  have haa (i j : TPIndex) : Commute (a i) (a j) :=
    ((hcs i.1 j.1).mul_right (hcb i.1 j.1)).mul_left
      (((hcb j.1 i.1).symm).mul_right (hbs i.1 j.1))
  obtain ⟨K,hK,hKg⟩ := tpGraph hA U tpOrigin a
  let k := star (U.col tpOrigin)*K*U.col tpOrigin
  have hkt := tpGraph_coeffComm hA U V tpOrigin a hr hK ht hrt
    (hrM _) (fun i j => tpPick_orth M i j (by decide : (1:ℕ) ≠ 2)) hKg
    (fun i => ⟨(ha i).1,(ha i).2,hat i⟩)
  have hkr : k*r=k := by dsimp [k]; rw [mul_assoc,U.right]
  have hrk : r*k=k := by dsimp [k]; simp only [← mul_assoc,transProjection_starFix hr (U.right tpOrigin)]
  have hkd : Commute k d := (hcomm k hrk hkr).symm
  have hk (i : TPIndex) : Commute k (a i) := by
    have hR : Commute k r := hkr.trans hrk.symm
    exact (hR.mul_right (hkd.pow_right _)).mul_right (hR.mul_right (hkt.pow_right _))
  obtain ⟨H,hH,hHg,hHk⟩ := tpGraphTensor hA U T tpOrigin a hr hK hKg
    (fun i j => tpPick_orth M i j (by decide : (1:ℕ) ≠ 3)) ha ha0 hsa haa hk
  have hHg' (v : A) : H*v=v ↔ tpSup hA T.col*v=v ∧
      ∀ i : TPIndex×TPIndex, star (T.col i)*v =
        ((r*d^(tpDegree i))*(r*t^(tpDegree i)))*(star (T.col (tpOrigin,tpOrigin))*v) := by
    rw [hHg]
    have hmul (i : TPIndex×TPIndex) : a i.1*a i.2=c (tpDegree i)*b (tpDegree i) := by
      dsimp only [a,tpDegree]
      calc
        _ = c i.1.1*(b i.1.1*c i.2.1)*b i.2.1 := by noncomm_ring
        _ = (c i.1.1*c i.2.1)*(b i.1.1*b i.2.1) := by rw [← (hcb _ _).eq]; noncomm_ring
        _ = _ := by rw [hcm,hbm]
    simp only [hmul,c,b]
  have hgk := tpBinColumns hA hr hd hd' hds hdd hrt htr ht (hcomm _ hrt htr)
    T F (fun i j => hFM i _) hH hG hg hHg'
  have hks : star k=k := by simp only [k,star_mul,star_star,hK.isSelfAdjoint.star_eq,mul_assoc]
  refine ⟨k,hks,hrk,?_⟩
  rw [← pow_two,← hHk,← hgk,hGe]

private theorem tpNormalizeOrthogonal (hA : IsBaerStarRing A) {p r z : A}
    (hp : IsFiniteProjection p) (hr : IsStarProjection r)
    (hpr : p*r=0) (hrz : leftProjection hA z=r) (hzp : z*p=z)
    (F : TPFrame r ℕ) (hpF : ∀ i, p*F.col i=0) (hrF : ∀ i, r*F.col i=0) :
    IsFiniteProjection r := by
  let G := tpPick F 0 ℕ
  let B := tpPick F 1 ℕ
  let M := tpPick F 2 ℕ
  obtain ⟨t,D,x,ht,hrt,htr,hrD,hDp,hDL,hGram,hx,hxc⟩ :=
    tpRotations hA hp.1 hr hpr hrz hzp G B (fun i => hpF _) (fun i => hpF _)
      (fun i => hrF _) (fun i j => tpPick_orth F i j (by decide : (0:ℕ) ≠ 1))
  obtain ⟨k,hks,hrk,hkk⟩ := tpRootFromGeom hA hr G M
    (fun i j => tpPick_orth F i j (by decide : (0:ℕ) ≠ 2)) (fun i => hrF _) ht hrt hDL hx hxc
  have hSame : star (star D)*star D=star k*k := by rw [star_star,hks,hGram,hkk]
  have hCross : star (star D)*k=star k*star D := by
    have hz : D*k=0 := by
      calc
        _ = (D*p)*(r*k) := by rw [hDp,hrk]
        _ = D*(p*r)*k := by noncomm_ring
        _ = 0 := by rw [hpr,mul_zero,zero_mul]
    simpa only [star_mul,star_star, hks, hz] using (tpStarZero hz).symm
  have hL : leftProjection hA k=r := by
    rw [← hDL]
    apply tpEqSupport hA
    intro a
    have h (u : A) : a*u=0 ↔ a*(u*star u)=0 := by
      constructor
      · intro hh; rw [← mul_assoc,hh,zero_mul]
      · intro hh
        have htest : star (star (a*u))*star (a*u)=0 := by
          calc
            _ = a*(u*star u)*star a := by simp only [star_mul,star_star]; noncomm_ring
            _ = 0 := by rw [hh,zero_mul]
        have HH := transProjection_star_mul_zero hA htest
        simpa only [star_star,star_zero] using congrArg star HH
    rw [h k,h D,hks,hkk,hGram]
  obtain ⟨v,hv,hv'⟩ := transProjection_equalGramSupports hA hSame hCross
  have hf : IsFiniteProjection (leftProjection hA (star D)) :=
    transProjection_mono hp (transProjection_left hA (star D)).1
      (transProjection_left_le hA (transProjection_starFix hp.1 hDp))
  rw [← hL]
  exact transProjection_equiv hA hf (transProjection_left hA k).1 hv hv'

end

theorem OMA.solution : type_of% @OMA.S_mo_304310.main := by
  intro A _ _ hA p hp x
  let y := x * p
  let q := leftProjection hA y
  have hq : IsStarProjection q := (transProjection_left hA y).1
  refine ⟨hq, ?_⟩
  rintro a ⟨ha, haa⟩
  by_contra hn
  have hyp : y * p = y := by dsimp [y]; rw [mul_assoc, hp.1.isIdempotentElem.eq]
  obtain ⟨p', r, z, hp', hr, hpr, hz, hzr, F, hF, hFr, hpo⟩ :=
    tpFinishRoom hA hp hyp (q := q) rfl ha haa hn
  exact hr (tpNormalizeOrthogonal hA hp' hpr hpo hzr hz F hF hFr)
