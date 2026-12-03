import OMAStatements.S_mo_176074

open Set Filter
open scoped Topology
open OMA.S_mo_176074

namespace MO176074

abbrev Space := Fin 2 → ℂ

def first (x : Space) : ℂ := x 0

def second (x : Space) : ℂ := x 1

def point (z w : ℂ) : Space := Fin.cons z (fun _ => w)

@[simp] theorem first_point (z w : ℂ) : first (point z w) = z := rfl

@[simp] theorem second_point (z w : ℂ) : second (point z w) = w := rfl

theorem differentiable_coord (i : Fin 2) : Differentiable ℂ (fun x : Space => x i) :=
  (ContinuousLinearMap.proj i : Space →L[ℂ] ℂ).differentiable

theorem differentiable_first : Differentiable ℂ first := differentiable_coord 0

theorem differentiable_second : Differentiable ℂ second := differentiable_coord 1

theorem differentiable_point (w : ℂ) : Differentiable ℂ (fun z => point z w) := by
  apply differentiable_pi.2
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const w

theorem continuous_point : Continuous (fun zw : ℂ × ℂ => point zw.1 zw.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

def right : Set Space := {x | 0 < (second x).re}

def left : Set Space := {x | (second x).re < 0 ∧ first x ≠ 0}

def domain : Set Space := right ∪ left

theorem isOpen_right : IsOpen right :=
  isOpen_lt continuous_const (Complex.continuous_re.comp differentiable_second.continuous)

theorem isOpen_left : IsOpen left :=
  (isOpen_lt (Complex.continuous_re.comp differentiable_second.continuous) continuous_const).inter
    (isOpen_ne_fun differentiable_first.continuous continuous_const)

theorem isOpen_domain : IsOpen domain := isOpen_right.union isOpen_left

noncomputable def reciprocal (x : Space) : ℂ := if 0 < (second x).re then 0 else (first x)⁻¹

theorem differentiable_reciprocal : DifferentiableOn ℂ reciprocal domain := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  rcases hx with hR | hL
  · have he : reciprocal =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
      by
        filter_upwards [isOpen_right.mem_nhds hR] with y hy
        exact if_pos hy
    exact ((differentiable_const (0 : ℂ)).differentiableAt).congr_of_eventuallyEq he
  · have he : reciprocal =ᶠ[𝓝 x] (fun y => (first y)⁻¹) :=
      by
        filter_upwards [isOpen_left.mem_nhds hL] with y hy
        exact if_neg (not_lt_of_gt hy.1)
    exact (differentiable_first.differentiableAt.inv hL.2).congr_of_eventuallyEq he

theorem one_le_mul_norm {z : ℂ} (hz : z ≠ 0) {M : ℝ} (hM : ‖z⁻¹‖ ≤ M) :
    1 ≤ M * ‖z‖ := by
  have h := mul_le_mul_of_nonneg_right hM (norm_nonneg z)
  rwa [norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)] at h

theorem convex_domain : IsHolomorphicallyConvex domain := by
  intro K hK hKU
  let H : Set Space := {x | x ∈ domain ∧
    ∀ f : Space → ℂ, DifferentiableOn ℂ f domain →
      ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M}
  change IsCompact H
  have hHU : H ⊆ domain := fun _ h => h.1
  have hbound (f : Space → ℂ) (hf : DifferentiableOn ℂ f domain) :
      ∃ M : ℝ, ∀ x ∈ H, ‖f x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
    exact ⟨M, fun x hx => hx.2 f hf M hM⟩
  have hclosure : closure H ⊆ domain := by
    intro x hx
    rcases lt_trichotomy (second x).re 0 with hneg | hzero | hpos
    · by_cases h : first x = 0
      · obtain ⟨M, hM⟩ := hbound reciprocal differentiable_reciprocal
        have hclosed : IsClosed ({y : Space | 0 ≤ (second y).re} ∪
            {y : Space | 1 ≤ M * ‖first y‖}) :=
          (isClosed_le continuous_const (Complex.continuous_re.comp
            differentiable_second.continuous)).union
            (isClosed_le continuous_const (continuous_const.mul
              differentiable_first.continuous.norm))
        have hh : H ⊆ {y : Space | 0 ≤ (second y).re} ∪
            {y : Space | 1 ≤ M * ‖first y‖} := by
          intro y hy
          rcases hy.1 with hR | hL
          · exact Or.inl (show 0 ≤ (second y).re from le_of_lt hR)
          · have hy' := hM y hy
            have heq : reciprocal y = (first y)⁻¹ := if_neg (not_lt_of_gt hL.1)
            rw [heq] at hy'
            exact Or.inr (one_le_mul_norm hL.2 hy')
        rcases closure_minimal hh hclosed hx with hx' | hx'
        · exact (not_le_of_gt hneg hx').elim
        · change 1 ≤ M * ‖first x‖ at hx'
          simp [h] at hx'
          linarith
      · exact Or.inr ⟨hneg, h⟩
    · let f : Space → ℂ := fun y => (second y - second x)⁻¹
      have hne (y : Space) (hy : y ∈ domain) : second y - second x ≠ 0 := by
        intro he
        have hre : (second y).re = 0 := by rw [sub_eq_zero.mp he, hzero]
        rcases hy with hR | hL
        · change 0 < (second y).re at hR
          rw [hre] at hR
          exact (lt_irrefl _ hR)
        · have hh := hL.1
          rw [hre] at hh
          exact (lt_irrefl _ hh)
      have hd : DifferentiableOn ℂ f domain :=
        (differentiable_second.sub (differentiable_const _)).differentiableOn.inv hne
      obtain ⟨M, hM⟩ := hbound f hd
      have hc : IsClosed {y : Space | 1 ≤ M * ‖second y - second x‖} :=
        isClosed_le continuous_const (continuous_const.mul
          (differentiable_second.continuous.sub continuous_const).norm)
      have hh : H ⊆ {y : Space | 1 ≤ M * ‖second y - second x‖} :=
        fun y hy => one_le_mul_norm (hne y hy.1) (hM y hy)
      have hx' : 1 ≤ M * ‖second x - second x‖ := closure_minimal hh hc hx
      simp at hx'
      linarith
    · exact Or.inl hpos
  have hsubset : closure H ⊆ H := by
    intro x hx
    have hxU := hclosure hx
    refine ⟨hxU, ?_⟩
    intro f hf M hM
    letI : (𝓝[H] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have ht : Tendsto (fun y => ‖f y‖) (𝓝[H] x) (𝓝 ‖f x‖) :=
      ((hf.continuousOn x hxU).mono hHU).norm
    exact isClosed_Iic.mem_of_tendsto ht
      (eventually_nhdsWithin_of_forall (fun y hy => hy.2 f hf M hM))
  have hclosed : IsClosed H := by
    rw [← hsubset.antisymm subset_closure]
    exact isClosed_closure
  choose R hR using fun i : Fin 2 => hbound (fun x => x i)
    (differentiable_coord i).differentiableOn
  have hbox : IsCompact {x : Space | ∀ i, x i ∈ Metric.closedBall (0 : ℂ) (R i)} :=
    isCompact_pi_infinite (fun i => isCompact_closedBall _ _)
  apply hbox.of_isClosed_subset hclosed
  intro x hx i
  simpa [Metric.mem_closedBall, dist_zero_right] using hR i x hx

def testCompact : Set Space :=
  (fun zw : ℂ × ℂ => point zw.1 zw.2) ''
    (Metric.sphere 0 1 ×ˢ Metric.closedBall (-1) (1 / 2))

theorem isCompact_test : IsCompact testCompact :=
  ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image continuous_point

theorem negative_of_closedBall {w : ℂ} (hw : w ∈ Metric.closedBall (-1 : ℂ) (1 / 2)) :
    w.re < 0 := by
  have hw' : ‖w - (-1 : ℂ)‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hre := Complex.abs_re_le_norm (w - (-1 : ℂ))
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at hre
  linarith [le_abs_self (w.re - -1)]

theorem test_subset : testCompact ⊆ domain := by
  rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
  apply Or.inr
  change (second (point z w)).re < 0 ∧ first (point z w) ≠ 0
  rw [first_point, second_point]
  refine ⟨negative_of_closedBall hw, ?_⟩
  have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  intro h
  simp [h] at hz'

end MO176074


open Set Filter Polynomial
open scoped Topology

namespace MO176074

theorem infinite_open {S : Set ℂ} (hS : IsOpen S) (hne : S.Nonempty) : S.Infinite := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS z hz
  have hinj : Function.Injective (fun t : ℝ => z + (t : ℂ)) :=
    fun a b h => Complex.ofReal_injective (add_left_cancel h)
  apply ((Ioo_infinite hr).image hinj.injOn).mono
  rintro _ ⟨t, ht, rfl⟩
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht.1]
  exact ht.2

theorem dense_nonroots {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    Dense {z : ℂ | Q.eval z ≠ 0} := by
  intro z
  apply Metric.mem_closure_iff.mpr
  intro r hr
  have hi := infinite_open Metric.isOpen_ball ⟨z, Metric.mem_ball_self hr⟩
  obtain ⟨y, hy, hne⟩ := hi.exists_notMem_finite (finite_setOfPred_isRoot hQ)
  exact ⟨y, hne, by simpa only [Metric.mem_ball, dist_comm] using hy⟩

theorem eq_on_nonroots {Q : Polynomial ℂ} (hQ : Q ≠ 0) {V : Set ℂ} (hV : IsOpen V)
    {f g : ℂ → ℂ} (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (he : ∀ z ∈ V, Q.eval z ≠ 0 → f z = g z) : EqOn f g V := by
  intro z hz
  let S : Set ℂ := {x : ℂ | Q.eval x ≠ 0} ∩ V
  have hcl : z ∈ closure S := hV.closure_inter ⟨dense_nonroots hQ z, hz⟩
  have hSV : S ⊆ V := inter_subset_right
  haveI : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hf' : Tendsto f (𝓝[S] z) (𝓝 (f z)) := (hf z hz).mono hSV
  have hg' : Tendsto g (𝓝[S] z) (𝓝 (g z)) := (hg z hz).mono hSV
  have he' : f =ᶠ[𝓝[S] z] g := eventually_nhdsWithin_of_forall (fun x hx => he x hx.2 hx.1)
  exact tendsto_nhds_unique_of_eventuallyEq hf' hg' he'

theorem divides_of_continuous {P Q : Polynomial ℂ} (hQ : Q ≠ 0) {g : ℂ → ℂ}
    (hg : Continuous g) (he : ∀ z, g z * Q.eval z = P.eval z) : Q ∣ P := by
  induction hN : Q.natDegree using Nat.strong_induction_on generalizing P Q with
  | h n ih =>
    by_cases h0 : Q.natDegree = 0
    · have hC := eq_C_of_natDegree_eq_zero h0
      rw [hC] at hQ ⊢
      exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hQ (by simp [h])))).dvd
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Q
        (ne_of_gt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)))
      have hp : P.IsRoot a := by
        have h := he a
        rw [show Q.eval a = 0 from ha, mul_zero] at h
        exact h.symm
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha
      obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hp
      have hq0 : q ≠ 0 := by
        intro h
        exact hQ (by simp [hq, h])
      have hdeg : q.natDegree < n := by
        rw [← hN, hq, natDegree_mul (X_sub_C_ne_zero a) hq0,
          natDegree_X_sub_C]
        omega
      have hmul : ∀ z, g z * q.eval z = p.eval z := by
        intro z
        apply eq_on_nonroots (X_sub_C_ne_zero a) isOpen_univ
          (hg.mul q.continuous).continuousOn p.continuous.continuousOn _ (mem_univ z)
        intro t _ ht
        have h := he t
        rw [hq, hp, eval_mul, eval_mul] at h
        change g t * q.eval t = p.eval t
        rw [← mul_assoc, mul_comm (g t), mul_assoc] at h
        exact mul_left_cancel₀ ht h
      obtain ⟨r, hr⟩ := ih q.natDegree hdeg hq0 hmul rfl
      exact ⟨r, by rw [hp, hq, hr, mul_assoc]⟩

noncomputable def specialize (w : ℂ) (P : Polynomial (Polynomial ℂ)) : Polynomial ℂ :=
  P.map (evalRingHom w)

theorem specialize_ne_zero {Q : Polynomial (Polynomial ℂ)} {w : ℂ}
    (hw : Q.leadingCoeff.eval w ≠ 0) : specialize w Q ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff Q.natDegree) h
  exact hw (by simpa [specialize, coeff_map, coeff_natDegree] using hc)

theorem specialize_natDegree {Q : Polynomial (Polynomial ℂ)} {w : ℂ}
    (hw : Q.leadingCoeff.eval w ≠ 0) : (specialize w Q).natDegree = Q.natDegree :=
  congrArg (fun d : WithBot ℕ => d.unbotD 0)
    (degree_map_eq_of_leadingCoeff_ne_zero (evalRingHom w) hw)

theorem transfer_divisibility {P Q : Polynomial (Polynomial ℂ)} {S : Set ℂ}
    (hS : S.Infinite) (hgood : ∀ w ∈ S, Q.leadingCoeff.eval w ≠ 0)
    (hdiv : ∀ w ∈ S, specialize w Q ∣ specialize w P) :
    ∀ w : ℂ, Q.leadingCoeff.eval w ≠ 0 → specialize w Q ∣ specialize w P := by
  have hQ : Q ≠ 0 := by
    obtain ⟨w, hw⟩ := hS.nonempty
    intro h
    exact hgood w hw (by simp [h])
  induction hN : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hP : P = 0
    · intro w _
      simp [specialize, hP]
    by_cases hlt : P.natDegree < Q.natDegree
    · have hzero (w : ℂ) (hw : w ∈ S) : specialize w P = 0 := by
        by_contra hn
        have hd := natDegree_le_of_dvd (hdiv w hw) hn
        rw [specialize_natDegree (hgood w hw)] at hd
        exact (not_le_of_gt hlt) (hd.trans natDegree_map_le)
      have hp : P = 0 := by
        apply Polynomial.ext
        intro i
        rw [coeff_zero]
        apply eq_zero_of_infinite_isRoot
        refine hS.mono ?_
        intro w hw
        have hc := congrArg (fun p : Polynomial ℂ => p.coeff i) (hzero w hw)
        simpa [IsRoot, specialize, coeff_map] using hc
      exact (hP hp).elim
    · let A : Polynomial (Polynomial ℂ) := C Q.leadingCoeff * P
      let B : Polynomial (Polynomial ℂ) :=
        C P.leadingCoeff * X ^ (P.natDegree - Q.natDegree) * Q
      have hA0 : A ≠ 0 := mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hQ)) hP
      have hB0 : C P.leadingCoeff * X ^ (P.natDegree - Q.natDegree) ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP))
          (pow_ne_zero _ X_ne_zero)
      have hdegA : A.natDegree = P.natDegree := natDegree_C_mul (leadingCoeff_ne_zero.mpr hQ)
      have hdegB : B.natDegree = P.natDegree := by
        dsimp only [B]
        rw [natDegree_mul hB0 hQ, natDegree_C_mul (leadingCoeff_ne_zero.mpr hP),
          natDegree_X_pow]
        omega
      have hdeg : A.degree = B.degree := by
        rw [degree_eq_natDegree hA0, degree_eq_natDegree (mul_ne_zero hB0 hQ), hdegA, hdegB]
      have hlead : A.leadingCoeff = B.leadingCoeff := by
        simp only [A, B, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
        exact mul_comm _ _
      have hBdiv (w : ℂ) : specialize w Q ∣ specialize w B := by
        simp only [specialize, B, Polynomial.map_mul]
        exact dvd_mul_left _ _
      have hR (w : ℂ) (hw : w ∈ S) : specialize w Q ∣ specialize w (A - B) := by
        simp only [specialize, Polynomial.map_sub]
        apply dvd_sub _ (hBdiv w)
        simp only [A, specialize, Polynomial.map_mul]
        exact dvd_mul_of_dvd_right (hdiv w hw) _
      have hAll (w : ℂ) (hw : Q.leadingCoeff.eval w ≠ 0) :
          specialize w Q ∣ specialize w (A - B) := by
        by_cases hz : A - B = 0
        · simp [specialize, hz]
        · have hd : (A - B).natDegree < n := by
            rw [← hN, ← hdegA]
            exact natDegree_lt_natDegree hz (degree_sub_lt hdeg hA0 hlead)
          exact ih _ hd hR rfl w hw
      intro w hw
      have hadd := dvd_add (hAll w hw) (hBdiv w)
      rw [show specialize w (A - B) + specialize w B = specialize w A by
        simp [specialize]] at hadd
      have hunit : IsUnit (C (Q.leadingCoeff.eval w)) :=
        isUnit_C.mpr (isUnit_iff_ne_zero.mpr hw)
      apply hunit.dvd_mul_left.mp
      simpa [A, specialize, Polynomial.map_mul, Polynomial.map_C] using hadd

end MO176074

namespace MO176074

open Polynomial

noncomputable def twoAsPoly (p : MvPolynomial (Fin 2) ℂ) : Polynomial (Polynomial ℂ) :=
  ((MvPolynomial.finSuccEquiv ℂ 1) p).map
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toRingHom

theorem twoAsPoly_injective : Function.Injective twoAsPoly :=
  (map_injective _ (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective).comp
    (MvPolynomial.finSuccEquiv ℂ 1).injective

theorem specialized_eval (p : MvPolynomial (Fin 2) ℂ) (z w : ℂ) :
    (specialize w (twoAsPoly p)).eval z = MvPolynomial.eval (point z w) p := by
  let firstEquiv := (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv.toRingHom
  let coeffEquiv := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toRingHom
  let e := (evalRingHom z).comp
    ((mapRingHom (evalRingHom w)).comp ((mapRingHom coeffEquiv).comp firstEquiv))
  have he : e = MvPolynomial.eval (point z w) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change (specialize w (twoAsPoly (MvPolynomial.C a))).eval z =
        MvPolynomial.eval (point z w) (MvPolynomial.C a)
      have hC : (MvPolynomial.finSuccEquiv ℂ 1) (MvPolynomial.C a) =
          C (MvPolynomial.C a) := by
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using
          (MvPolynomial.finSuccEquiv ℂ 1).commutes a
      simp [specialize, twoAsPoly, hC, MvPolynomial.uniqueAlgEquiv_apply]
    · intro i
      fin_cases i
      · change (specialize w (twoAsPoly (MvPolynomial.X 0))).eval z =
          MvPolynomial.eval (point z w) (MvPolynomial.X 0)
        simp [twoAsPoly, specialize, MvPolynomial.finSuccEquiv_X_zero, point]
      · change (specialize w (twoAsPoly (MvPolynomial.X (Fin.succ 0)))).eval z =
          MvPolynomial.eval (point z w) (MvPolynomial.X (Fin.succ 0))
        have hx : (MvPolynomial.finSuccEquiv ℂ 1)
            (MvPolynomial.X (Fin.succ (0 : Fin 1))) = C (MvPolynomial.X 0) :=
          MvPolynomial.finSuccEquiv_X_succ
        rw [twoAsPoly, hx]
        simp [specialize, MvPolynomial.uniqueAlgEquiv_apply, point]
  exact RingHom.congr_fun he p

theorem continuousOn_slice {g : Space → ℂ} (hg : DifferentiableOn ℂ g domain)
    {w : ℂ} {V : Set ℂ} (hw : MapsTo (fun z => point z w) V domain) :
    ContinuousOn (fun z => g (point z w)) V :=
  hg.continuousOn.comp (differentiable_point w).continuous.continuousOn hw

theorem no_rational_approx (g : Space → ℂ)
    (hg : IsHolomorphicRationalRestriction domain g)
    (happrox : ∀ x ∈ testCompact, ‖g x - reciprocal x‖ < (1 / 2 : ℝ)) : False := by
  classical
  obtain ⟨hg, p, q, hq, hpq⟩ := hg
  let P := twoAsPoly p
  let Q := twoAsPoly q
  have hQ : Q ≠ 0 := by
    intro h
    exact hq (twoAsPoly_injective (h.trans (by simp [twoAsPoly])))
  have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  let S : Set ℂ := {w | 0 < w.re} \ {w | Q.leadingCoeff.IsRoot w}
  have hS : S.Infinite := by
    apply Set.Infinite.sdiff _ (finite_setOfPred_isRoot hlc)
    apply infinite_open (isOpen_lt continuous_const Complex.continuous_re)
    exact ⟨1, by change 0 < (1 : ℂ).re; norm_num⟩
  have hgood : ∀ w ∈ S, Q.leadingCoeff.eval w ≠ 0 := fun _ h => h.2
  have heval {z w : ℂ} (hz : point z w ∈ domain)
      (hne : (specialize w Q).eval z ≠ 0) :
      g (point z w) = (specialize w P).eval z / (specialize w Q).eval z := by
    simpa only [P, Q, specialized_eval] using
      hpq (point z w) hz (by simpa only [Q, specialized_eval] using hne)
  have houter (w : ℂ) (hw : w ∈ S) : specialize w Q ∣ specialize w P := by
    have hmem (z : ℂ) : point z w ∈ domain :=
      Or.inl (by
        change 0 < (second (point z w)).re
        rw [second_point]
        exact hw.1)
    have hcon : Continuous (fun z => g (point z w)) :=
      continuousOn_univ.mp (continuousOn_slice hg (fun z _ => hmem z))
    apply divides_of_continuous (specialize_ne_zero (hgood w hw)) hcon
    intro z
    apply eq_on_nonroots (specialize_ne_zero (hgood w hw)) isOpen_univ
      (hcon.mul (specialize w Q).continuous).continuousOn
      (specialize w P).continuous.continuousOn _ (mem_univ z)
    intro t _ ht
    change g (point t w) * (specialize w Q).eval t = (specialize w P).eval t
    rw [heval (hmem t) ht]
    exact div_mul_cancel₀ _ ht
  have hball : (Metric.ball (-1 : ℂ) (1 / 2)).Infinite :=
    infinite_open Metric.isOpen_ball ⟨-1, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨w, hw, hwQ⟩ := hball.exists_notMem_finite (finite_setOfPred_isRoot hlc)
  obtain ⟨r, hr⟩ := transfer_divisibility hS hgood houter w hwQ
  have hwK : w ∈ Metric.closedBall (-1 : ℂ) (1 / 2) := Metric.ball_subset_closedBall hw
  have hwn := negative_of_closedBall hwK
  let V : Set ℂ := {z | z ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun continuous_id continuous_const
  have hmem (z : ℂ) (hz : z ∈ V) : point z w ∈ domain :=
    Or.inr (show (second (point z w)).re < 0 ∧ first (point z w) ≠ 0 from
      ⟨by simpa only [second_point] using hwn, by rw [first_point]; exact hz⟩)
  have hpoly : EqOn (fun z => g (point z w)) (fun z => r.eval z) V := by
    apply eq_on_nonroots (specialize_ne_zero hwQ) hV
      (continuousOn_slice hg hmem) r.continuous.continuousOn
    intro z hz hn
    rw [heval (hmem z hz) hn]
    apply (div_eq_iff hn).2
    have h := congrArg (eval z) hr
    simpa only [eval_mul, mul_comm] using h
  let F : ℂ → ℂ := fun z => z * r.eval z - 1
  have hF : Differentiable ℂ F := (differentiable_id.mul r.differentiable).sub
    (differentiable_const _)
  have hcircle (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) : ‖F z‖ ≤ 1 / 2 := by
    have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := by
      intro he
      simp [he] at hnorm
    have hzK : point z w ∈ testCompact := ⟨(z, w), ⟨hz, hwK⟩, rfl⟩
    have happ := happrox _ hzK
    have heq : reciprocal (point z w) = z⁻¹ := by
      simp [reciprocal, not_lt_of_gt hwn]
    have hp : g (point z w) = r.eval z := hpoly hz0
    rw [hp, heq] at happ
    change ‖z * r.eval z - 1‖ ≤ 1 / 2
    rw [show z * r.eval z - 1 = z * (r.eval z - z⁻¹) by
      rw [mul_sub, mul_inv_cancel₀ hz0], norm_mul, hnorm, one_mul]
    exact happ.le
  have hzero : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) :=
    subset_closure (Metric.mem_ball_self (by norm_num))
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hF.diffContOnCl (fun z hz => hcircle z (Metric.frontier_ball_subset_sphere hz)) hzero
  norm_num [F] at hmax

end MO176074

open MO176074 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176074.main) := by
  intro h
  obtain ⟨g, hg, ha⟩ := h 2 domain isOpen_domain convex_domain reciprocal
    differentiable_reciprocal testCompact isCompact_test test_subset (1 / 2) (by norm_num)
  exact MO176074.no_rational_approx g hg ha
