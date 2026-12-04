module

public import OriginalClaim

@[expose] public section

open OMA.S_mo_431114
open scoped Polynomial

section

open MvPolynomial

noncomputable def torusP : MvPolynomial (Fin 3) ℂ :=
  X 1 * X 2

noncomputable def torusQ : MvPolynomial (Fin 3) ℂ :=
  X 1 * X 0 ^ 2 + 2 * X 1 ^ 2 * X 2 - X 2 ^ 3

noncomputable def torusCurve : MvPolynomial (Fin 3) ℂ :=
  torusQ ^ 2 - torusP ^ 3

lemma torusCurve_eval (v : Fin 3 → ℂ) :
    torusCurve.eval v =
      (v 1 * v 0 ^ 2 + 2 * v 1 ^ 2 * v 2 - v 2 ^ 3) ^ 2 - (v 1 * v 2) ^ 3 := by
  simp only [torusCurve, torusQ, torusP, map_sub, map_pow, map_mul, map_add, eval_X,
    map_ofNat]

lemma torusCurve_degree : torusCurve.IsHomogeneous 6 := by
  have hp : torusP.IsHomogeneous 2 :=
    (isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2)
  have hc : (2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := by
    simpa only [map_ofNat] using (isHomogeneous_C (Fin 3) (2 : ℂ) : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0)
  have hq : torusQ.IsHomogeneous 3 :=
    (((isHomogeneous_X ℂ 1).mul ((isHomogeneous_X ℂ 0).pow 2)).add
      ((hc.mul ((isHomogeneous_X ℂ 1).pow 2)).mul (isHomogeneous_X ℂ 2))).sub
      ((isHomogeneous_X ℂ 2).pow 3)
  exact (hq.pow 2).sub (hp.pow 3)

lemma torusCurve_ne_zero : torusCurve ≠ 0 := by
  intro h
  have he := torusCurve_eval (fun _ => 1)
  rw [h, map_zero] at he
  norm_num at he

lemma torusCurve_smul (v : Fin 3 → ℂ) (c : ℂ) :
    torusCurve.eval (c • v) = c ^ 6 * torusCurve.eval v := by
  rw [torusCurve_eval, torusCurve_eval]
  change ((c * v 1) * (c * v 0) ^ 2 + 2 * (c * v 1) ^ 2 * (c * v 2) -
    (c * v 2) ^ 3) ^ 2 - ((c * v 1) * (c * v 2)) ^ 3 = _
  ring

lemma torusCurve_chart_analytic (i : Fin 3) (a : Fin 2 → ℂ) :
    AnalyticAt ℂ (fun z : Fin 2 → ℂ => torusCurve.eval (Fin.insertNth i (1 : ℂ) z)) a := by
  have hcoord (k : Fin 3) :
      AnalyticAt ℂ (fun z : Fin 2 → ℂ => Fin.insertNth (α := fun _ => ℂ) i 1 z k) a := by
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simpa only [Fin.insertNth_apply_same] using (analyticAt_const (v := (1 : ℂ)) (x := a))
    · simp only [Fin.insertNth_apply_succAbove]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt a
  rw [show (fun z : Fin 2 → ℂ => torusCurve.eval (Fin.insertNth i (1 : ℂ) z)) =
    (fun z =>
      ((i.insertNth (α := fun _ => ℂ) 1 z 1) * (i.insertNth (α := fun _ => ℂ) 1 z 0) ^ 2 +
        2 * (i.insertNth (α := fun _ => ℂ) 1 z 1) ^ 2 * (i.insertNth (α := fun _ => ℂ) 1 z 2) -
        (i.insertNth (α := fun _ => ℂ) 1 z 2) ^ 3) ^ 2 -
      ((i.insertNth (α := fun _ => ℂ) 1 z 1) * (i.insertNth (α := fun _ => ℂ) 1 z 2)) ^ 3) by
        funext z
        exact torusCurve_eval _]
  exact (((hcoord 1).mul ((hcoord 0).pow 2)).add
    ((analyticAt_const.mul ((hcoord 1).pow 2)).mul (hcoord 2)) |>.sub
      ((hcoord 2).pow 3) |>.pow 2).sub (((hcoord 1).mul (hcoord 2)).pow 3)

lemma torusCurve_smooth_point (i : Fin 3) (a : Fin 2 → ℂ)
    (ha : a ∈ affineZeroLocus torusCurve i)
    (hd : fderiv ℂ (fun z : Fin 2 → ℂ => torusCurve.eval (Fin.insertNth i (1 : ℂ) z)) a ≠ 0) :
    ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ a ∈ U ∧
    ∃ (k : ℕ) (g : Fin (k + 1) → (Fin 2 → ℂ) → ℂ),
      (∀ j, AnalyticOnNhd ℂ (g j) U ∧ g j a = 0 ∧ fderiv ℂ (g j) a ≠ 0) ∧
      (∀ y ∈ U, (y ∈ affineZeroLocus torusCurve i ↔ ∃ j, g j y = 0)) := by
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, 0,
    fun _ z => torusCurve.eval (Fin.insertNth i (1 : ℂ) z), ?_, ?_⟩
  · intro j
    exact ⟨fun z _ => torusCurve_chart_analytic i z, ha, hd⟩
  · intro y hy
    exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

end

section

open Polynomial

lemma quad_irred {R : Type*} [CommRing R] [IsDomain R] (D : R)
    (hD : ∀ r : R, r ^ 2 ≠ D) : Irreducible ((X : R[X]) ^ 2 - C D) := by
  let f : R[X] := X ^ 2 - C D
  have hf : f.Monic := monic_X_pow_sub_C D (by decide)
  have hn : f.natDegree = 2 := natDegree_X_pow_sub_C
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    have := hf.isUnit_iff.mp hu
    rw [this, natDegree_one] at hn
    omega
  · intro a b hab
    have hab0 : a * b ≠ 0 := hab ▸ hf.ne_zero
    have ha0 : a ≠ 0 := by intro h; exact hab0 (by simp [h])
    have hb0 : b ≠ 0 := by intro h; exact hab0 (by simp [h])
    have hl : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab]
      exact hf
    by_cases ha : a.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero ha, ← ha]
      exact (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hl⟩).map C
    by_cases hb : b.natDegree = 0
    · right
      rw [eq_C_of_natDegree_eq_zero hb, ← hb]
      exact (isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by simpa [mul_comm] using hl⟩).map C
    have hdeg := natDegree_mul ha0 hb0
    rw [← hab, hn] at hdeg
    have ha1 : a.natDegree = 1 := by omega
    let r : R := -(b.leadingCoeff * a.coeff 0)
    have hra : a.eval r = 0 := by
      nth_rw 1 [eq_X_add_C_of_natDegree_le_one (show a.natDegree ≤ 1 by omega)]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rw [← ha1]
      change a.leadingCoeff * (-(b.leadingCoeff * a.coeff 0)) + a.coeff 0 = 0
      calc
        _ = -(a.leadingCoeff * b.leadingCoeff * a.coeff 0) + a.coeff 0 := by ring
        _ = 0 := by simp [hl]
    have he : eval r ((X : R[X]) ^ 2 - C D) = eval r (a * b) := congrArg (eval r) hab
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul, hra, zero_mul] at he
    exact (hD r (sub_eq_zero.mp he)).elim

noncomputable def aux (s : ℂ) : ℂ[X] := X ^ 2 * (X ^ 4 + C s * X - 2)

lemma aux_not_square (s : ℂ) (hs : s ^ 2 = 1) (r : ℂ[X]) : r ^ 2 ≠ aux s := by
  intro hr
  have hs0 : s ≠ 0 := by intro hz; simp [hz] at hs
  have hs3 : s ^ 3 = s := by calc
    s ^ 3 = s ^ 2 * s := by ring
    _ = s := by rw [hs, one_mul]
  have hs4 : s ^ 4 = 1 := by calc
    s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 1 := by simp [hs]
  have h := congrArg (eval s) hr
  simp [aux, hs, hs4, ← pow_two] at h
  have h0 : r.eval s = 0 := by
    norm_num at h
    exact h
  have hd := congrArg (fun p : ℂ[X] => p.derivative.eval s) hr
  simp [aux, derivative_pow, derivative_mul, derivative_add, derivative_sub, h0, hs, hs3, hs4,
    ← pow_two] at hd
  norm_num at hd
  exact hs0 (by linear_combination -hd / 5)

noncomputable def negT : ℂ[X] →+* ℂ[X] := eval₂RingHom C (-X)

noncomputable def quadT (s : ℂ) : (ℂ[X])[X] := X ^ 2 - C (aux s)

lemma quadT_irred (s : ℂ) (hs : s ^ 2 = 1) : Irreducible (quadT s) :=
  quad_irred (aux s) (aux_not_square s hs)

lemma quadT_swap : (quadT 1).map negT = quadT (-1) := by
  simp [quadT, negT, aux, Polynomial.eval₂RingHom]
  ring

lemma quadT_ne_dvd : ¬ quadT (-1) ∣ quadT 1 := by
  rintro ⟨c, hc⟩
  have hm (s : ℂ) : (quadT s).Monic := monic_X_pow_sub_C _ (by decide)
  have hd (s : ℂ) : (quadT s).natDegree = 2 := natDegree_X_pow_sub_C
  have hc0 : c ≠ 0 := by
    intro he
    exact (hm 1).ne_zero (by simp [hc, he])
  have hcn := natDegree_mul (hm (-1)).ne_zero hc0
  rw [← hc, hd, hd] at hcn
  have hcdeg : c.natDegree = 0 := by omega
  have hcl := congrArg leadingCoeff hc
  rw [leadingCoeff_mul, (hm 1).leadingCoeff, (hm (-1)).leadingCoeff, one_mul] at hcl
  have hc1 : c = 1 := by
    rw [eq_C_of_natDegree_eq_zero hcdeg, ← hcdeg]
    exact congrArg C hcl.symm
  have heq : aux (1 : ℂ) = aux (-1) := by
    have h := congrArg (fun f : (ℂ[X])[X] => f.coeff 0) (by simpa [hc1] using hc)
    simpa [quadT, coeff_sub, coeff_X_pow] using h
  have h := congrArg (eval (1 : ℂ)) heq
  norm_num [aux] at h

lemma quadT_product (a b : (ℂ[X])[X]) (ha : a.map negT = a) (hb : b.map negT = b)
    (hab : quadT 1 * quadT (-1) = a * b) : IsUnit a ∨ IsUnit b := by
  have hp := quadT_irred 1 (by norm_num)
  have hm := quadT_irred (-1) (by norm_num)
  have hpd : Prime (quadT 1) := irreducible_iff_prime.mp hp
  have hmd : Prime (quadT (-1)) := irreducible_iff_prime.mp hm
  have step (u v : (ℂ[X])[X]) (hu : u.map negT = u)
      (huv : quadT 1 * quadT (-1) = u * v) (hd : quadT 1 ∣ u) : IsUnit v := by
    rcases hd with ⟨c, hc⟩
    have hq : quadT (-1) ∣ u := by
      refine ⟨c.map negT, ?_⟩
      simpa only [hu, Polynomial.map_mul, quadT_swap] using congrArg (Polynomial.map negT) hc
    have hcv : quadT (-1) = c * v := by
      apply mul_left_cancel₀ hp.ne_zero
      simpa only [hc, mul_assoc] using huv
    rcases hm.isUnit_or_isUnit hcv with hcu | hv
    · have hq' := hmd.dvd_mul.mp (show quadT (-1) ∣ quadT 1 * c by rwa [← hc])
      rcases hq' with hq' | hq'
      · exact (quadT_ne_dvd hq').elim
      · exact (hmd.not_isUnit (isUnit_of_dvd_unit hq' hcu)).elim
    · exact hv
  have hd : quadT 1 ∣ a * b := hab ▸ dvd_mul_right _ _
  rcases hpd.dvd_mul.mp hd with hd | hd
  · exact Or.inr (step a b ha hab hd)
  · exact Or.inl (step b a hb (hab.trans (mul_comm a b)) hd)

end

section

open Polynomial

noncomputable def torusOuter : (MvPolynomial (Fin 2) ℂ)[X] :=
  (Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 2 +
    Polynomial.C (2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 1 ^ 3)) ^ 2 -
    Polynomial.C ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ 3)

lemma torusOuter_equiv : MvPolynomial.finSuccEquiv ℂ 2 torusCurve = torusOuter := by
  have h1 := MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (j := (0 : Fin 2))
  have h2 := MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (j := (1 : Fin 2))
  rw [Fin.succ_zero_eq_one] at h1
  rw [Fin.succ_one_eq_two] at h2
  simp only [torusCurve, torusQ, torusP, torusOuter, map_pow, map_sub, map_mul, map_add,
    map_ofNat, h1, h2, MvPolynomial.finSuccEquiv_X_zero]
  ring

lemma torusOuter_lc : torusOuter.leadingCoeff = MvPolynomial.X 0 ^ 2 := by
  let x : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  let q : (MvPolynomial (Fin 2) ℂ)[X] :=
    Polynomial.C x * Polynomial.X ^ 2 + Polynomial.C (2 * x ^ 2 * y - y ^ 3)
  have hdx : (Polynomial.C x * Polynomial.X ^ 2).natDegree = 2 := by
    rw [natDegree_C_mul (MvPolynomial.X_ne_zero _), natDegree_X_pow]
  have hdq : q.natDegree = 2 := by
    dsimp only [q]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hdx]; decide), hdx]
  have hlq : q.leadingCoeff = x := by
    rw [← coeff_natDegree, hdq]
    simp only [q, coeff_add, Polynomial.coeff_C_mul, coeff_X_pow, if_true,
      mul_one, coeff_C, Nat.reduceEqDiff, if_false, add_zero]
  have hdp : (q ^ 2).natDegree = 4 := by rw [natDegree_pow, hdq]
  change (q ^ 2 - Polynomial.C ((x * y) ^ 3)).leadingCoeff = x ^ 2
  rw [← coeff_natDegree, natDegree_sub_eq_left_of_natDegree_lt
    (by rw [natDegree_C, hdp]; decide), hdp, coeff_sub]
  rw [show (q ^ 2).coeff 4 = (q ^ 2).leadingCoeff by rw [← hdp, coeff_natDegree]]
  simp only [leadingCoeff_pow, hlq, coeff_C, Nat.reduceEqDiff, if_false, sub_zero]

noncomputable def torusCoeff : MvPolynomial (Fin 2) ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 1 else Polynomial.X ^ 2)

lemma torusCoeff_fixed : negT.comp torusCoeff = torusCoeff := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [torusCoeff, negT, Polynomial.eval₂RingHom]
  · intro i
    fin_cases i <;>
      norm_num [torusCoeff, negT, Polynomial.eval₂RingHom, MvPolynomial.eval₂Hom_X']

lemma torusOuter_image : torusOuter.map torusCoeff = quadT 1 * quadT (-1) := by
  have hx : torusCoeff (MvPolynomial.X 0) = 1 := by
    norm_num [torusCoeff, MvPolynomial.eval₂Hom_X']
  have hy : torusCoeff (MvPolynomial.X 1) = Polynomial.X ^ 2 := by
    norm_num [torusCoeff, MvPolynomial.eval₂Hom_X']
  have htwo : torusCoeff 2 = 2 := map_ofNat _ _
  simp [torusOuter, hx, hy, htwo, quadT, aux]
  ring

lemma torusOuter_coeff_not_dvd : ¬ MvPolynomial.X 0 ∣ torusOuter.coeff 0 := by
  rintro ⟨d, hd⟩
  let ev : MvPolynomial (Fin 2) ℂ →+* ℂ :=
    MvPolynomial.eval (fun i => if i = 0 then 0 else 1)
  have he : ev (Polynomial.eval 0 torusOuter) = ev (MvPolynomial.X 0 * d) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hd]
  simp only [torusOuter, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add] at he
  norm_num [ev, MvPolynomial.eval_X] at he

lemma torusOuter_constant_factor (a b : (MvPolynomial (Fin 2) ℂ)[X])
    (hab : torusOuter = a * b) (ha : IsUnit (a.map torusCoeff)) : IsUnit a := by
  have hlead : a.leadingCoeff * b.leadingCoeff = MvPolynomial.X 0 ^ 2 := by
    rw [← leadingCoeff_mul, ← hab, torusOuter_lc]
  have hma : torusCoeff a.leadingCoeff ≠ 0 := by
    have h := congrArg torusCoeff hlead
    have hx : torusCoeff (MvPolynomial.X 0) = 1 := by
      norm_num [torusCoeff, MvPolynomial.eval₂Hom_X']
    simp only [map_mul, map_pow, hx, one_pow] at h
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have hadeg : a.natDegree = 0 := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero torusCoeff hma]
    obtain ⟨r, hr, he⟩ := Polynomial.isUnit_iff.mp ha
    rw [← he, natDegree_C]
  have haC : a = Polynomial.C a.leadingCoeff := by
    simpa only [leadingCoeff, hadeg] using eq_C_of_natDegree_eq_zero hadeg
  have hp : Prime (MvPolynomial.X (R := ℂ) (0 : Fin 2)) := by
    apply (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv ℂ 1)).mp
    rw [MvPolynomial.finSuccEquiv_X_zero]
    exact Polynomial.prime_X
  obtain ⟨n, -, hn⟩ := (dvd_prime_pow hp 2).mp ⟨b.leadingCoeff, hlead.symm⟩
  by_cases hn0 : n = 0
  · have hc : IsUnit a.leadingCoeff := hn.symm.isUnit (by rw [hn0, pow_zero]; exact isUnit_one)
    rw [haC]
    exact hc.map Polynomial.C
  · have hd : MvPolynomial.X 0 ∣ a.leadingCoeff :=
      (dvd_pow_self _ hn0).trans hn.symm.dvd
    apply (torusOuter_coeff_not_dvd ?_).elim
    rw [hab, haC, Polynomial.coeff_C_mul]
    exact dvd_mul_of_dvd_left hd _

lemma torusOuter_irred : Irreducible torusOuter := by
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro h
    have hu := h.map (Polynomial.mapRingHom torusCoeff)
    change IsUnit (torusOuter.map torusCoeff) at hu
    rw [torusOuter_image] at hu
    exact (quadT_irred 1 (by norm_num)).not_isUnit (isUnit_of_dvd_unit (dvd_mul_right _ _) hu)
  · intro a b hab
    have fixed (u : (MvPolynomial (Fin 2) ℂ)[X]) :
        (u.map torusCoeff).map negT = u.map torusCoeff := by
      rw [Polynomial.map_map, torusCoeff_fixed]
    have h : quadT 1 * quadT (-1) = a.map torusCoeff * b.map torusCoeff := by
      rw [← torusOuter_image, hab, Polynomial.map_mul]
    rcases quadT_product _ _ (fixed a) (fixed b) h with ha | hb
    · exact Or.inl (torusOuter_constant_factor a b hab ha)
    · exact Or.inr (torusOuter_constant_factor b a (hab.trans (mul_comm a b)) hb)

lemma torusCurve_irred : Irreducible torusCurve := by
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ 2)).mp
  rw [torusOuter_equiv]
  exact torusOuter_irred

end

section

noncomputable def torusGradient (v : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  let p := v 1 * v 2
  let q := v 1 * v 0 ^ 2 + 2 * v 1 ^ 2 * v 2 - v 2 ^ 3
  if k = 0 then 4 * q * v 1 * v 0 else
    if k = 1 then 2 * q * (v 0 ^ 2 + 4 * v 1 * v 2) - 3 * p ^ 2 * v 2 else
      2 * q * (2 * v 1 ^ 2 - 3 * v 2 ^ 2) - 3 * p ^ 2 * v 1

lemma torusGradient_euler (v : Fin 3 → ℂ) :
    v 0 * torusGradient v 0 + v 1 * torusGradient v 1 + v 2 * torusGradient v 2 =
      6 * torusCurve.eval v := by
  rw [torusCurve_eval]
  norm_num [torusGradient, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]
  ring

lemma torusGradient_line (v : Fin 3 → ℂ) (k : Fin 3) :
    HasDerivAt (fun t : ℂ => torusCurve.eval (fun l => v l + t * (if l = k then 1 else 0)))
      (torusGradient v k) 0 := by
  let f (l : Fin 3) (t : ℂ) := v l + t * (if l = k then 1 else 0)
  have hc (l : Fin 3) : HasDerivAt (f l) (if l = k then 1 else 0) 0 := by
    have h := (hasDerivAt_const (0 : ℂ) (v l)).add
      ((hasDerivAt_id (0 : ℂ)).mul_const (if l = k then (1 : ℂ) else 0))
    simp only [one_mul, zero_add] at h
    convert h using 1 <;> rfl
  have hq := (((hc 1).mul ((hc 0).pow 2)).add
    (((hasDerivAt_const (0 : ℂ) (2 : ℂ)).mul ((hc 1).pow 2)).mul (hc 2))).sub
      ((hc 2).pow 3)
  have hp := (hc 1).mul (hc 2)
  have hf := (hq.pow 2).sub (hp.pow 3)
  convert hf using 1 <;> try rfl
  · funext t
    exact torusCurve_eval _
  · fin_cases k <;> simp [torusGradient, f, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] <;> try ring_nf <;> tauto

lemma torusGradient_of_chart (i : Fin 3) (a : Fin 2 → ℂ) (j : Fin 2)
    (hd : fderiv ℂ (fun z : Fin 2 → ℂ => torusCurve.eval (Fin.insertNth i (1 : ℂ) z)) a = 0) :
    torusGradient (Fin.insertNth i (1 : ℂ) a) (i.succAbove j) = 0 := by
  let e : Fin 2 → ℂ := fun l => if l = j then 1 else 0
  let v : Fin 3 → ℂ := Fin.insertNth i (1 : ℂ) a
  let c : ℂ → (Fin 2 → ℂ) := fun t => a + t • e
  have hc : HasDerivAt c e 0 := by
    have h := (hasDerivAt_const (0 : ℂ) a).add ((hasDerivAt_id (0 : ℂ)).smul_const e)
    simp only [one_smul, zero_add] at h
    convert h using 1 <;> rfl
  have hf := (torusCurve_chart_analytic i a).differentiableAt.hasFDerivAt
  have hca : c 0 = a := by simp [c]
  rw [← hca] at hf
  have h := hf.comp_hasDerivAt (0 : ℂ) hc
  change HasDerivAt (fun t => torusCurve.eval (Fin.insertNth i (1 : ℂ) (c t)))
    (fderiv ℂ (fun z : Fin 2 → ℂ => torusCurve.eval (Fin.insertNth i (1 : ℂ) z)) (c 0) e) 0 at h
  rw [hca, hd] at h
  have hline : (fun t => torusCurve.eval (Fin.insertNth i (1 : ℂ) (c t))) =
      (fun t : ℂ => torusCurve.eval (fun l => v l + t * (if l = i.succAbove j then 1 else 0))) := by
    funext t
    apply congrArg (fun w : Fin 3 → ℂ => torusCurve.eval w)
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨k, rfl⟩
    · simp [v]
    · simp [v, c, e, Pi.add_apply, Pi.smul_apply, Fin.succAbove_right_injective.eq_iff]
  rw [hline] at h
  exact (torusGradient_line v (i.succAbove j)).unique h

lemma torusGradient_chart_critical (i : Fin 3) (a : Fin 2 → ℂ)
    (ha : a ∈ affineZeroLocus torusCurve i)
    (hd : fderiv ℂ (fun z : Fin 2 → ℂ => torusCurve.eval (Fin.insertNth i (1 : ℂ) z)) a = 0) :
    ∀ k, torusGradient (Fin.insertNth i (1 : ℂ) a) k = 0 := by
  let v : Fin 3 → ℂ := Fin.insertNth i (1 : ℂ) a
  have eqv : torusCurve.eval v = 0 := ha
  have hEuler := torusGradient_euler v
  rw [eqv, mul_zero] at hEuler
  have hv : v i = 1 := Fin.insertNth_apply_same _ _ _
  have g (j : Fin 2) : torusGradient v (i.succAbove j) = 0 :=
    torusGradient_of_chart i a j hd
  have gi : torusGradient v i = 0 := by
    fin_cases i
    · have h0 := g 0
      have h1 := g 1
      change torusGradient v 1 = 0 at h0
      change torusGradient v 2 = 0 at h1
      change v 0 = 1 at hv
      change torusGradient v 0 = 0
      simpa only [h0, h1, hv, mul_zero, one_mul, add_zero] using hEuler
    · have h0 := g 0
      have h1 := g 1
      change torusGradient v 0 = 0 at h0
      change torusGradient v 2 = 0 at h1
      change v 1 = 1 at hv
      change torusGradient v 1 = 0
      simpa only [h0, h1, hv, mul_zero, one_mul, zero_add, add_zero] using hEuler
    · have h0 := g 0
      have h1 := g 1
      change torusGradient v 0 = 0 at h0
      change torusGradient v 1 = 0 at h1
      change v 2 = 1 at hv
      change torusGradient v 2 = 0
      simpa only [h0, h1, hv, mul_zero, one_mul, zero_add, add_zero] using hEuler
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · exact gi
  · exact g j

lemma torusGradient_critical_coords (v : Fin 3 → ℂ) (h : torusCurve.eval v = 0)
    (hg : ∀ k, torusGradient v k = 0) : v 2 = 0 ∧ (v 1 = 0 ∨ v 0 = 0) := by
  let x := v 1
  let y := v 2
  let z := v 0
  let p := x * y
  let q := x * z ^ 2 + 2 * x ^ 2 * y - y ^ 3
  have hF : q ^ 2 - p ^ 3 = 0 := (torusCurve_eval v).symm.trans h
  have hp : p = 0 := by
    by_contra hp
    have hx : x ≠ 0 := fun h => hp (by simp [p, h])
    have hy : y ≠ 0 := fun h => hp (by simp [p, h])
    have hq : q ≠ 0 := by
      intro hq
      have h := sub_eq_zero.mp hF
      rw [hq, zero_pow (by decide : 2 ≠ 0)] at h
      exact (pow_ne_zero 3 hp) h.symm
    have hz' : 4 * q * x * z = 0 := hg 0
    have hz : z = 0 := (mul_eq_zero.mp hz').resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hq) hx)
    let A : ℂ := 2 * x ^ 2 - y ^ 2
    have hqA : q = y * A := by dsimp [q, A]; rw [hz]; ring
    have hF' : (y * A) ^ 2 - (x * y) ^ 3 = 0 := by
      simpa only [hqA, p] using hF
    have hAy : A ^ 2 - x ^ 3 * y = 0 := by
      apply (mul_eq_zero.mp (show y ^ 2 * (A ^ 2 - x ^ 3 * y) = 0 by
        linear_combination hF')).resolve_left (pow_ne_zero 2 hy)
    have hG : 2 * q * (2 * x ^ 2 - 3 * y ^ 2) - 3 * p ^ 2 * x = 0 := hg 2
    have hG' : 2 * (y * A) * (2 * x ^ 2 - 3 * y ^ 2) - 3 * (x * y) ^ 2 * x = 0 := by
      simpa only [hqA, p] using hG
    have hBy : 2 * A * (2 * x ^ 2 - 3 * y ^ 2) - 3 * x ^ 3 * y = 0 := by
      apply (mul_eq_zero.mp (show y * (2 * A * (2 * x ^ 2 - 3 * y ^ 2) -
        3 * x ^ 3 * y) = 0 by
          linear_combination hG')).resolve_left hy
    have hA0 : A ≠ 0 := fun he => hq (by rw [hqA, he, mul_zero])
    have hC : 2 * x ^ 2 + 3 * y ^ 2 = 0 := by
      refine (mul_eq_zero.mp (show A * (2 * x ^ 2 + 3 * y ^ 2) = 0 from ?_)).resolve_left hA0
      dsimp only [A] at hAy hBy ⊢
      linear_combination 3 * hAy - hBy
    have hD : 64 * x - 9 * y = 0 := by
      refine (mul_eq_zero.mp (show x ^ 3 * (64 * x - 9 * y) = 0 from ?_)).resolve_left
        (pow_ne_zero 3 hx)
      dsimp only [A] at hAy
      linear_combination 9 * hAy + (14 * x ^ 2 - 3 * y ^ 2) * hC
    have hEq : (9 * y) ^ 2 - (64 * x) ^ 2 = 0 :=
      sub_eq_zero.mpr (congrArg (fun t : ℂ => t ^ 2) (sub_eq_zero.mp hD).symm)
    have hBad : (12450 : ℂ) * x ^ 2 = 0 := by
      linear_combination 81 * hC - 3 * hEq
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)) hBad
  have hq : q = 0 := by
    have he := sub_eq_zero.mp hF
    rw [hp, zero_pow (by decide : 3 ≠ 0)] at he
    exact (mul_eq_zero.mp (by simpa only [pow_two] using he)).elim id id
  have hy : y = 0 := by
    rcases mul_eq_zero.mp (show x * y = 0 from hp) with hx | hy
    · have he : -(y ^ 3) = 0 := by simpa [q, hx] using hq
      by_contra hy
      exact (neg_ne_zero.mpr (pow_ne_zero 3 hy)) he
    · exact hy
  refine ⟨hy, ?_⟩
  have he : x * z ^ 2 = 0 := by simpa [q, hy] using hq
  rcases mul_eq_zero.mp he with hx | hz
  · exact Or.inl hx
  · right
    exact (mul_eq_zero.mp (by simpa only [pow_two] using hz)).elim id id

end

lemma torusChart_critical (i : Fin 3) (a : Fin 2 → ℂ)
    (ha : a ∈ affineZeroLocus torusCurve i)
    (hd : fderiv ℂ (fun z : Fin 2 → ℂ => torusCurve.eval (Fin.insertNth i (1 : ℂ) z)) a = 0) :
    (i = 0 ∨ i = 1) ∧ a = 0 := by
  have h := torusGradient_critical_coords (Fin.insertNth i (1 : ℂ) a) ha
    (torusGradient_chart_critical i a ha hd)
  fin_cases i
  · have hy : a 1 = 0 := h.1
    have hx : a 0 = 0 := h.2.resolve_right one_ne_zero
    refine ⟨Or.inl rfl, ?_⟩
    funext j
    fin_cases j
    · exact hx
    · exact hy
  · have hy : a 1 = 0 := h.1
    have hz : a 0 = 0 := h.2.resolve_left one_ne_zero
    refine ⟨Or.inr rfl, ?_⟩
    funext j
    fin_cases j
    · exact hz
    · exact hy
  · exact (one_ne_zero (show (1 : ℂ) = 0 from h.1)).elim


open Filter Set
open scoped Topology

noncomputable def torusScale (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)

lemma torusScale_toCLM (c : ℂ) (hc : c ≠ 0) :
    (torusScale c hc : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ c := by
  ext
  rfl

lemma torusAnalyticInverse {f d : ℂ → ℂ} (s : ℂ)
    (h : ∀ z, HasStrictDerivAt f (d z) z) (hc : Continuous d) (hs : d s ≠ 0) :
    ∃ g : ℂ → ℂ, g (f s) = s ∧ AnalyticAt ℂ g (f s) ∧
      ∀ᶠ u in 𝓝 (f s), f (g u) = u := by
  have hd (z : ℂ) (hz : d z ≠ 0) : HasStrictFDerivAt f ((torusScale (d z) hz : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) z := by
    rw [torusScale_toCLM]
    exact (h z).hasStrictFDerivAt
  let e := (hd s hs).toOpenPartialHomeomorph f
  have he : (e : ℂ → ℂ) = f := (hd s hs).toOpenPartialHomeomorph_coe
  have hs' : s ∈ e.source := (hd s hs).mem_toOpenPartialHomeomorph_source
  have ht : f s ∈ e.target := (hd s hs).image_mem_toOpenPartialHomeomorph_target
  have hleft : e.symm (f s) = s := by
    rw [← he]
    exact e.left_inv hs'
  refine ⟨e.symm, hleft, ?_, ?_⟩
  · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hc' : ContinuousAt (fun z => d (e.symm z)) (f s) :=
      hc.continuousAt.comp (e.continuousAt_symm ht)
    have hne : ∀ᶠ z in 𝓝 (f s), d (e.symm z) ≠ 0 :=
      hc'.eventually_ne (by rw [hleft]; exact hs)
    filter_upwards [e.open_target.eventually_mem ht, hne] with z hzt hzn
    have hd' := hd (e.symm z) hzn
    rw [← he] at hd'
    exact (e.hasStrictFDerivAt_symm hzt hd').differentiableAt
  · filter_upwards [e.open_target.eventually_mem ht] with z hz
    rw [← he]
    exact e.right_inv hz

lemma torusCubicInverse (s : ℂ) (hs : s ^ 2 = 1) :
    ∃ g : ℂ → ℂ, g 0 = s ∧ AnalyticAt ℂ g 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), g u - (g u) ^ 3 = u := by
  let f : ℂ → ℂ := fun z => z - z ^ 3
  have hf (w : ℂ) : HasStrictDerivAt f (1 - 3 * w ^ 2) w := by
    have h := (hasStrictDerivAt_id w).sub ((hasStrictDerivAt_id w).pow 3)
    convert h using 1 <;> try rfl
    norm_num
  have he : f s = 0 := by
    change s - s ^ 3 = 0
    rw [show s ^ 3 = s ^ 2 * s by ring, hs, one_mul, sub_self]
  have h := torusAnalyticInverse s hf (by fun_prop) (by norm_num [hs])
  rw [he] at h
  exact h

lemma torusSquareInverse :
    ∃ g : ℂ → ℂ, g 1 = 1 ∧ AnalyticAt ℂ g 1 ∧
      ∀ᶠ u in 𝓝 (1 : ℂ), (g u) ^ 2 = u := by
  let f : ℂ → ℂ := fun z => z ^ 2
  have hf (w : ℂ) : HasStrictDerivAt f (2 * w) w := by
    have h := (hasStrictDerivAt_id w).pow 2
    convert h using 1 <;> try rfl
    norm_num
  have he : f 1 = 1 := by simp [f]
  have h := torusAnalyticInverse 1 hf (by fun_prop) (by norm_num)
  rw [he] at h
  exact h

lemma torusBranchRoot (a b w : ℂ) (hw : w ≠ 0) (h : w - w ^ 3 = b * a) :
    (a / w) ^ 2 = a ^ 2 + b * (a / w) ^ 3 := by
  field_simp
  linear_combination a ^ 2 * h

lemma torusBranchRoots_iff (a b q w₁ w₂ : ℂ) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (h₁ : w₁ - w₁ ^ 3 = b * a) (h₂ : w₂ - w₂ ^ 3 = b * a)
    (hw : w₁ ^ 3 ≠ w₂ ^ 3)
    (hunit : 1 - b ^ 2 *
      ((a ^ 2 + b * q) + (a ^ 2 + b * (a / w₂) ^ 3) + (a ^ 2 + b * (a / w₁) ^ 3)) ≠ 0) :
    q ^ 2 = (a ^ 2 + b * q) ^ 3 ↔ q = (a / w₁) ^ 3 ∨ q = (a / w₂) ^ 3 := by
  let r := (a / w₁) ^ 3
  let s := (a / w₂) ^ 3
  let f (z : ℂ) := z ^ 2 - (a ^ 2 + b * z) ^ 3
  let g (z : ℂ) := z + r - b *
    ((a ^ 2 + b * z) ^ 2 + (a ^ 2 + b * z) * (a ^ 2 + b * r) + (a ^ 2 + b * r) ^ 2)
  have hr : f r = 0 := by
    change ((a / w₁) ^ 3) ^ 2 - (a ^ 2 + b * (a / w₁) ^ 3) ^ 3 = 0
    rw [← torusBranchRoot a b w₁ hw₁ h₁]
    ring
  have hs : f s = 0 := by
    change ((a / w₂) ^ 3) ^ 2 - (a ^ 2 + b * (a / w₂) ^ 3) ^ 3 = 0
    rw [← torusBranchRoot a b w₂ hw₂ h₂]
    ring
  have hdiff (z : ℂ) : f z - f r = (z - r) * g z := by
    dsimp only [f, g]
    ring
  constructor
  · intro h
    change q = r ∨ q = s
    by_cases ha : a = 0
    · left
      have hh : q ^ 2 * (1 - b ^ 3 * q) = 0 := by
        rw [ha] at h
        linear_combination h
      have hu : 1 - b ^ 3 * q ≠ 0 := by
        convert hunit using 1
        simp [ha]
        ring
      have he := (mul_eq_zero.mp hh).resolve_right hu
      have hq : q = 0 := (mul_eq_zero.mp (by simpa only [pow_two] using he)).elim id id
      simp [hq, r, ha]
    have hrs : s ≠ r := by
      intro he
      change (a / w₂) ^ 3 = (a / w₁) ^ 3 at he
      rw [div_pow, div_pow] at he
      have hmul := (div_eq_div_iff (pow_ne_zero 3 hw₂) (pow_ne_zero 3 hw₁)).mp he
      exact hw (mul_left_cancel₀ (pow_ne_zero 3 ha) hmul)
    have hgs : g s = 0 := by
      have he := hdiff s
      rw [hs, hr, sub_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hrs)
    have hbig : g q - g s = (q - s) *
        (1 - b ^ 2 * ((a ^ 2 + b * q) + (a ^ 2 + b * s) + (a ^ 2 + b * r))) := by
      dsimp only [g]
      ring
    have hg : g q = 0 → q = s := by
      intro hg
      rw [hg, hgs, sub_zero] at hbig
      exact sub_eq_zero.mp ((mul_eq_zero.mp hbig.symm).resolve_right hunit)
    have he := hdiff q
    have hfq : f q = 0 := sub_eq_zero.mpr h
    rw [hfq, hr, sub_zero] at he
    rcases mul_eq_zero.mp he.symm with hqr | hgq
    · exact Or.inl (sub_eq_zero.mp hqr)
    · exact Or.inr (hg hgq)
  · rintro (h | h)
    · exact sub_eq_zero.mp (h ▸ hr)
    · exact sub_eq_zero.mp (h ▸ hs)

lemma torusBranches_of_local_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {x : E} {P Q A B : E → ℂ}
    (hS : ∀ᶠ y in 𝓝 x, y ∈ S ↔ Q y ^ 2 = P y ^ 3)
    (hP : ∀ᶠ y in 𝓝 x, P y = A y ^ 2 + B y * Q y)
    (ha : AnalyticAt ℂ A x) (hb : AnalyticAt ℂ B x) (hq : AnalyticAt ℂ Q x)
    (ha0 : A x = 0) (hq0 : Q x = 0) (hqd : fderiv ℂ Q x ≠ 0) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ (k : ℕ) (g : Fin (k + 1) → E → ℂ),
        (∀ j, AnalyticOnNhd ℂ (g j) U ∧ g j x = 0 ∧ fderiv ℂ (g j) x ≠ 0) ∧
        (∀ y ∈ U, (y ∈ S ↔ ∃ j, g j y = 0)) := by
  obtain ⟨w₁, hw₁, haw₁, hi₁⟩ := torusCubicInverse 1 (by norm_num)
  obtain ⟨w₂, hw₂, haw₂, hi₂⟩ := torusCubicInverse (-1) (by norm_num)
  let t (y : E) := B y * A y
  have ht0 : t x = 0 := by simp [t, ha0]
  have ht : AnalyticAt ℂ t x := hb.mul ha
  have htend : Tendsto t (𝓝 x) (𝓝 0) := by
    rw [← ht0]
    exact ht.continuousAt
  let v₁ := w₁ ∘ t
  let v₂ := w₂ ∘ t
  have hv₁ : v₁ x = 1 := by rw [show v₁ x = w₁ (t x) from rfl, ht0, hw₁]
  have hv₂ : v₂ x = -1 := by rw [show v₂ x = w₂ (t x) from rfl, ht0, hw₂]
  have hav₁ : AnalyticAt ℂ v₁ x := haw₁.comp_of_eq ht ht0
  have hav₂ : AnalyticAt ℂ v₂ x := haw₂.comp_of_eq ht ht0
  have hne₁ : v₁ x ≠ 0 := by simp [hv₁]
  have hne₂ : v₂ x ≠ 0 := by simp [hv₂]
  let r₁ (y : E) := (A y / v₁ y) ^ 3
  let r₂ (y : E) := (A y / v₂ y) ^ 3
  have hder (v : E → ℂ) (hav : AnalyticAt ℂ v x) (hnv : v x ≠ 0) :
      HasFDerivAt (fun y => (A y / v y) ^ 3) (0 : E →L[ℂ] ℂ) x := by
    have hdiv := (ha.div hav hnv).differentiableAt.hasFDerivAt
    have hp := hdiv.pow 3
    have hz : ((3 • (A / v) x ^ (3 - 1)) • fderiv ℂ (A / v) x : E →L[ℂ] ℂ) = 0 := by
      ext y
      simp [ha0, smul_eq_mul, Pi.div_apply]
    rw [hz] at hp
    exact hp
  let g₁ (y : E) := Q y - r₁ y
  let g₂ (y : E) := Q y - r₂ y
  have hg₁ : AnalyticAt ℂ g₁ x := hq.sub ((ha.div hav₁ hne₁).pow 3)
  have hg₂ : AnalyticAt ℂ g₂ x := hq.sub ((ha.div hav₂ hne₂).pow 3)
  have hunit : ∀ᶠ y in 𝓝 x, 1 - B y ^ 2 *
      ((A y ^ 2 + B y * Q y) + (A y ^ 2 + B y * r₂ y) + (A y ^ 2 + B y * r₁ y)) ≠ 0 := by
    have hca := ha.continuousAt
    have hcb := hb.continuousAt
    have hcq := hq.continuousAt
    have hcr₁ : ContinuousAt r₁ x := ((ha.div hav₁ hne₁).pow 3).continuousAt
    have hcr₂ : ContinuousAt r₂ x := ((ha.div hav₂ hne₂).pow 3).continuousAt
    apply ContinuousAt.eventually_ne
    · fun_prop
    · simp [r₁, r₂, ha0, hq0]
  have hsep : ∀ᶠ y in 𝓝 x, v₁ y ^ 3 ≠ v₂ y ^ 3 := by
    have hc : ContinuousAt (fun y => v₁ y ^ 3 - v₂ y ^ 3) x :=
      ((hav₁.pow 3).sub (hav₂.pow 3)).continuousAt
    have h := hc.eventually_ne (y := 0) (by norm_num [hv₁, hv₂])
    filter_upwards [h] with y hy
    exact sub_ne_zero.mp hy
  have hnear : ∀ᶠ y in 𝓝 x, (AnalyticAt ℂ g₁ y ∧ AnalyticAt ℂ g₂ y) ∧
      (y ∈ S ↔ g₁ y = 0 ∨ g₂ y = 0) := by
    filter_upwards [hg₁.eventually_analyticAt, hg₂.eventually_analyticAt, hS, hP,
      htend.eventually hi₁, htend.eventually hi₂, hav₁.continuousAt.eventually_ne hne₁,
      hav₂.continuousAt.eventually_ne hne₂, hsep, hunit] with y hga₁ hga₂ hys hyp hyi₁ hyi₂
        hyn₁ hyn₂ hsep hunit
    refine ⟨⟨hga₁, hga₂⟩, hys.trans ?_⟩
    rw [hyp, torusBranchRoots_iff _ _ _ _ _ hyn₁ hyn₂ hyi₁ hyi₂ hsep hunit]
    exact or_congr sub_eq_zero.symm sub_eq_zero.symm
  obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.mp hnear
  refine ⟨U, hUo, hx, 1, fun j => if j = 0 then g₁ else g₂, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · simp only [if_pos hj]
      refine ⟨fun y hy => (hU y hy).1.1, by simp [g₁, r₁, ha0, hq0], ?_⟩
      have h := hq.differentiableAt.hasFDerivAt.sub (hder v₁ hav₁ hne₁)
      change fderiv ℂ (Q - fun y => (A y / v₁ y) ^ 3) x ≠ 0
      rw [h.fderiv, sub_zero]
      exact hqd
    · simp only [if_neg hj]
      refine ⟨fun y hy => (hU y hy).1.2, by simp [g₂, r₂, ha0, hq0], ?_⟩
      have h := hq.differentiableAt.hasFDerivAt.sub (hder v₂ hav₂ hne₂)
      change fderiv ℂ (Q - fun y => (A y / v₂ y) ^ 3) x ≠ 0
      rw [h.fderiv, sub_zero]
      exact hqd
  · intro y hy
    refine (hU y hy).2.trans ⟨?_, ?_⟩
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    · rintro ⟨j, h⟩
      by_cases hj : j = 0
      · exact Or.inl (by simpa [hj] using h)
      · exact Or.inr (by simpa [hj] using h)

lemma torusQ_nonzero_deriv {Q : (Fin 2 → ℂ) → ℂ}
    (hq : AnalyticAt ℂ Q 0) (e : Fin 2 → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hl : HasDerivAt (fun t : ℂ => Q (t • e)) c 0) : fderiv ℂ Q 0 ≠ 0 := by
  intro hd
  have he : HasDerivAt (fun t : ℂ => t • e) e 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const e
    simpa only [one_smul, id_eq] using h
  have h := hq.differentiableAt.hasFDerivAt
  have hQ : HasFDerivAt Q (fderiv ℂ Q 0) ((fun t : ℂ => t • e) 0) := by simpa using h
  have hf := hQ.comp_hasDerivAt (0 : ℂ) he
  change HasDerivAt (fun t : ℂ => Q (t • e)) ((fderiv ℂ Q 0) e) 0 at hf
  rw [hd, zero_apply] at hf
  exact hc (hl.unique hf)

lemma torusSingularBranches (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ 0 ∈ U ∧
    ∃ (k : ℕ) (g : Fin (k + 1) → (Fin 2 → ℂ) → ℂ),
      (∀ j, AnalyticOnNhd ℂ (g j) U ∧ g j 0 = 0 ∧ fderiv ℂ (g j) 0 ≠ 0) ∧
      (∀ y ∈ U, (y ∈ affineZeroLocus torusCurve i ↔ ∃ j, g j y = 0)) := by
  obtain ⟨s, hs, has, hsq⟩ := torusSquareInverse
  let L (j : Fin 2) : (Fin 2 → ℂ) → ℂ := fun a => a j
  have hL (j : Fin 2) : AnalyticAt ℂ (L j) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt 0
  rcases hi with rfl | rfl
  · let Q (a : Fin 2 → ℂ) := a 0 + 2 * a 0 ^ 2 * a 1 - a 1 ^ 3
    let P (a : Fin 2 → ℂ) := a 0 * a 1
    let D (a : Fin 2 → ℂ) := 1 + 2 * a 0 * a 1
    have hQ : AnalyticAt ℂ Q 0 := ((hL 0).add
      ((analyticAt_const.mul ((hL 0).pow 2)).mul (hL 1))).sub ((hL 1).pow 3)
    have hD : AnalyticAt ℂ D 0 := analyticAt_const.add
      ((analyticAt_const.mul (hL 0)).mul (hL 1))
    have hD0 : D 0 = 1 := by simp [D]
    have hSD : AnalyticAt ℂ (s ∘ D) 0 := has.comp_of_eq hD hD0
    have hSD0 : (s ∘ D) 0 = 1 := by simp [hD0, hs]
    let A (a : Fin 2 → ℂ) := a 1 ^ 2 / s (D a)
    let B (a : Fin 2 → ℂ) := a 1 / D a
    have hA : AnalyticAt ℂ A 0 := ((hL 1).pow 2).div hSD (by change (s ∘ D) 0 ≠ 0; rw [hSD0]; exact one_ne_zero)
    have hB : AnalyticAt ℂ B 0 := (hL 1).div hD (by simp [hD0])
    refine torusBranches_of_local_square (P := P) (Q := Q) (A := A) (B := B)
      ?_ ?_ hA hB hQ (by simp [A]) (by simp [Q]) ?_
    · filter_upwards with a
      change torusCurve.eval (Fin.insertNth 0 (1 : ℂ) a) = 0 ↔ _
      rw [torusCurve_eval]
      change (a 0 * 1 ^ 2 + 2 * a 0 ^ 2 * a 1 - a 1 ^ 3) ^ 2 - (a 0 * a 1) ^ 3 = 0 ↔ _
      simp [Q, P, sub_eq_zero]
    · have hDt : Tendsto D (𝓝 (0 : Fin 2 → ℂ)) (𝓝 1) := by
        rw [← hD0]
        exact hD.continuousAt
      filter_upwards [hDt.eventually hsq, hD.continuousAt.eventually_ne (by simp [hD0] : D 0 ≠ 0)]
        with a hsa hda
      change (s (D a)) ^ 2 = D a at hsa
      have hh : P a * D a = a 1 ^ 4 + a 1 * Q a := by
        dsimp [P, D, Q]
        ring
      dsimp only [A, B]
      rw [div_pow, hsa, div_mul_eq_mul_div, ← add_div]
      exact (eq_div_iff hda).mpr (by simpa only [← pow_mul] using hh)
    · apply torusQ_nonzero_deriv hQ ![1, 0] 1 one_ne_zero
      have h := hasDerivAt_id (0 : ℂ)
      convert h using 1 <;> try rfl
      funext t
      simp [Q]
  · let Q (a : Fin 2 → ℂ) := a 0 ^ 2 + 2 * a 1 - a 1 ^ 3
    let P (a : Fin 2 → ℂ) := a 1
    let D (a : Fin 2 → ℂ) := 1 - a 1 ^ 2 / 2
    let c : ℂ := Complex.I * (Real.sqrt (1/2) : ℝ)
    have hc : c ^ 2 = -(1/2 : ℂ) := by
      rw [show c = Complex.I * (Real.sqrt (1/2) : ℝ) by rfl, mul_pow, Complex.I_sq,
        ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
      norm_num
    have hQ : AnalyticAt ℂ Q 0 := (((hL 0).pow 2).add
      (analyticAt_const.mul (hL 1))).sub ((hL 1).pow 3)
    have hD : AnalyticAt ℂ D 0 := analyticAt_const.sub
      (((hL 1).pow 2).div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0))
    have hD0 : D 0 = 1 := by simp [D]
    have hSD : AnalyticAt ℂ (s ∘ D) 0 := has.comp_of_eq hD hD0
    have hSD0 : (s ∘ D) 0 = 1 := by simp [hD0, hs]
    let A (a : Fin 2 → ℂ) := (c * a 0) / s (D a)
    let B (a : Fin 2 → ℂ) := (1/2 : ℂ) / D a
    have hA : AnalyticAt ℂ A 0 := (analyticAt_const.mul (hL 0)).div hSD (by change (s ∘ D) 0 ≠ 0; rw [hSD0]; exact one_ne_zero)
    have hB : AnalyticAt ℂ B 0 := analyticAt_const.div hD (by simp [hD0])
    refine torusBranches_of_local_square (P := P) (Q := Q) (A := A) (B := B)
      ?_ ?_ hA hB hQ (by simp [A]) (by simp [Q]) ?_
    · filter_upwards with a
      change torusCurve.eval (Fin.insertNth 1 (1 : ℂ) a) = 0 ↔ _
      rw [torusCurve_eval]
      change (1 * a 0 ^ 2 + 2 * 1 ^ 2 * a 1 - a 1 ^ 3) ^ 2 - (1 * a 1) ^ 3 = 0 ↔ _
      simp [Q, P, sub_eq_zero]
    · have hDt : Tendsto D (𝓝 (0 : Fin 2 → ℂ)) (𝓝 1) := by
        rw [← hD0]
        exact hD.continuousAt
      filter_upwards [hDt.eventually hsq, hD.continuousAt.eventually_ne (by simp [hD0] : D 0 ≠ 0)]
        with a hsa hda
      change (s (D a)) ^ 2 = D a at hsa
      have hh : P a * D a = (-(1/2 : ℂ)) * a 0 ^ 2 + (1/2 : ℂ) * Q a := by
        dsimp [P, D, Q]
        ring
      dsimp only [A, B]
      rw [div_pow, hsa, mul_pow, hc, div_mul_eq_mul_div, ← add_div]
      exact (eq_div_iff hda).mpr hh
    · apply torusQ_nonzero_deriv hQ ![0, 1] 2 (by norm_num)
      have h := (((hasDerivAt_const (0 : ℂ) (2 : ℂ)).mul (hasDerivAt_id (0 : ℂ))).sub
        ((hasDerivAt_id (0 : ℂ)).pow 3))
      convert h using 1 <;> try rfl
      · funext t
        simp [Q, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      · norm_num


lemma torusCurve_smoothBranches (i : Fin 3) : HasSmoothBranches (affineZeroLocus torusCurve i) := by
  intro a ha
  by_cases hd : fderiv ℂ (fun z : Fin 2 → ℂ =>
      torusCurve.eval (Fin.insertNth i (1 : ℂ) z)) a = 0
  · obtain ⟨hi, rfl⟩ := torusChart_critical i a ha hd
    exact torusSingularBranches i hi
  · exact torusCurve_smooth_point i a ha hd

lemma torusCubic_simple (p q t : ℂ) (h : q ^ 2 - p ^ 3 ≠ 0)
    (ht : t ^ 3 - 3 * p * t - 2 * q = 0) : 3 * t ^ 2 - 3 * p ≠ 0 := by
  intro hd
  have hp : t ^ 2 = p := by linear_combination hd / 3
  have hq : q = -(t ^ 3) := by
    rw [← hp] at ht
    linear_combination -ht / 2
  apply h
  rw [← hp, hq]
  ring

lemma torusCubic_discriminant (u : ℂ) (hu : u ≠ 0) :
    ((u ^ 3 + u⁻¹ ^ 3) / 2) ^ 2 - 1 =
      ((u ^ 3 - u⁻¹ ^ 3) / 2) ^ 2 := by
  have hprod : u ^ 3 * u⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  linear_combination hprod

lemma torusNonabelian_of_cover {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) (x : X) (u v : p ⁻¹' {x})
    (α β : FundamentalGroup X x)
    (hfix : cov.monodromy α u = u) (hmove : cov.monodromy β u = v)
    (hneq : cov.monodromy α v ≠ v) :
    ¬ IsMulCommutative (FundamentalGroup X x) := by
  intro hc
  have h := congrArg (fun γ : FundamentalGroup X x => cov.monodromyPerm x γ u)
    (hc.is_comm.comm α β)
  change cov.monodromyPerm x (α * β) u = cov.monodromyPerm x (β * α) u at h
  simp only [map_mul, Equiv.Perm.mul_apply] at h
  simp only [cov.coe_monodromyPerm, hfix, hmove] at h
  exact hneq h


section

open Filter Set Topology
open scoped Topology

noncomputable local instance : TopologicalSpace ComplexProjectivePlane :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

abbrev TorusBase := ↥((projectiveZeroLocus torusCurve)ᶜ)

def torusDen (v : Fin 3 → ℂ) : ℝ :=
  Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (v 2)

lemma torusDen_ne_zero (v : Fin 3 → ℂ) (hv : v ≠ 0) : (torusDen v : ℂ) ≠ 0 := by
  intro hn
  have he : torusDen v = 0 := by exact_mod_cast hn
  have h0 := Complex.normSq_nonneg (v 0)
  have h1 := Complex.normSq_nonneg (v 1)
  have h2 := Complex.normSq_nonneg (v 2)
  apply hv
  funext k
  fin_cases k
  · apply Complex.normSq_eq_zero.mp
    change Complex.normSq (v 0) = 0
    dsimp [torusDen] at he
    linarith
  · apply Complex.normSq_eq_zero.mp
    change Complex.normSq (v 1) = 0
    dsimp [torusDen] at he
    linarith
  · apply Complex.normSq_eq_zero.mp
    change Complex.normSq (v 2) = 0
    dsimp [torusDen] at he
    linarith

noncomputable def torusMatEntry (i j : Fin 3) (v : Fin 3 → ℂ) : ℂ :=
  v i * (starRingEnd ℂ) (v j) / (torusDen v : ℂ)

lemma torusMatEntry_smul (i j : Fin 3) (v : Fin 3 → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hv : v ≠ 0) : torusMatEntry i j (c • v) = torusMatEntry i j v := by
  have hd : (torusDen (c • v) : ℂ) = c * (starRingEnd ℂ) c * torusDen v := by
    simp only [torusDen, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
      Complex.mul_conj, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hc' : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
  unfold torusMatEntry
  rw [hd]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  field_simp [hc, hc', torusDen_ne_zero v hv]

noncomputable def torusMat (i j : Fin 3) : ComplexProjectivePlane → ℂ :=
  Projectivization.lift (fun v => torusMatEntry i j v.val) (by
    intro a b c h
    have hc : c ≠ 0 := by
      intro he
      apply a.property
      rw [h, he, zero_smul]
    rw [h, torusMatEntry_smul i j b.val c hc b.property])

lemma torusMat_mk (i j : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    torusMat i j (Projectivization.mk ℂ v hv) = torusMatEntry i j v :=
  Projectivization.lift_mk _ _ _ _

lemma torusMat_continuous (i j : Fin 3) : Continuous (torusMat i j) := by
  apply continuous_coinduced_dom.mpr
  rw [show (torusMat i j ∘ Projectivization.mk' ℂ) =
    (fun v : {v : Fin 3 → ℂ // v ≠ 0} => torusMatEntry i j v.val) by
      funext v
      exact torusMat_mk i j v.val v.property]
  have hv (k : Fin 3) : Continuous (fun v : {v : Fin 3 → ℂ // v ≠ 0} => v.val k) :=
    (continuous_apply k).comp continuous_subtype_val
  have hd : Continuous (fun v : {v : Fin 3 → ℂ // v ≠ 0} => torusDen v.val) :=
    ((Complex.continuous_normSq.comp (hv 0)).add (Complex.continuous_normSq.comp (hv 1))).add
      (Complex.continuous_normSq.comp (hv 2))
  exact ((hv i).mul (Complex.continuous_conj.comp (hv j))).div
    (Complex.continuous_ofReal.comp hd) (fun v => torusDen_ne_zero v.val v.property)

def torusBaseChart (i : Fin 3) : Set TorusBase :=
  {b | torusMat i i b.val ≠ 0}

lemma torusBaseChart_open (i : Fin 3) : IsOpen (torusBaseChart i) :=
  isOpen_ne_fun ((torusMat_continuous i i).comp continuous_subtype_val) continuous_const

lemma torusBaseChart_mk (i : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (b : TorusBase) (hb : b.val = Projectivization.mk ℂ v hv) :
    b ∈ torusBaseChart i ↔ v i ≠ 0 := by
  change torusMat i i b.val ≠ 0 ↔ _
  rw [hb, torusMat_mk, torusMatEntry, Complex.mul_conj]
  have hd := torusDen_ne_zero v hv
  simp [hd]

lemma torusBaseChart_exists (b : TorusBase) : ∃ i, b ∈ torusBaseChart i := by
  have h : ∃ v : Fin 3 → ℂ, ∃ hv : v ≠ 0, b.val = Projectivization.mk ℂ v hv :=
    Projectivization.ind (fun v hv => ⟨v, hv, rfl⟩) b.val
  obtain ⟨v, hv, hb⟩ := h
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hi
  exact ⟨i, (torusBaseChart_mk i v hv b hb).mpr hi⟩

noncomputable def torusNorm (i : Fin 3) (b : TorusBase) (k : Fin 3) : ℂ :=
  torusMat k i b.val / torusMat i i b.val

lemma torusNorm_continuousAt (i k : Fin 3) (b : TorusBase) (hb : b ∈ torusBaseChart i) :
    ContinuousAt (fun b => torusNorm i b k) b :=
  ((torusMat_continuous k i).comp continuous_subtype_val).continuousAt.div
    ((torusMat_continuous i i).comp continuous_subtype_val).continuousAt hb

lemma torusNorm_mk (i : Fin 3) (b : TorusBase) (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (hb : b.val = Projectivization.mk ℂ v hv) (hi : v i ≠ 0) (k : Fin 3) :
    torusNorm i b k = v k / v i := by
  simp only [torusNorm, hb, torusMat_mk, torusMatEntry]
  have hi' : (starRingEnd ℂ) (v i) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hi
  field_simp [hi, hi', torusDen_ne_zero v hv]

end

section

open Filter Set Topology
open scoped Topology

noncomputable local instance : TopologicalSpace ComplexProjectivePlane :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

lemma torusComplement_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ (projectiveZeroLocus torusCurve)ᶜ ↔ torusCurve.eval v ≠ 0 := by
  constructor
  · intro hm hz
    exact hm ⟨⟨v, hv⟩, hz, rfl⟩
  · intro hz hm
    obtain ⟨u, hu, he⟩ := hm
    change torusCurve.eval u.val = 0 at hu
    change Projectivization.mk ℂ u.val u.property = Projectivization.mk ℂ v hv at he
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ v u.val hv u.property).mp he.symm
    change (c : ℂ) • u.val = v at hc
    exact hz (by rw [← hc, torusCurve_smul, hu, mul_zero])

noncomputable def torusCoefP (v : Fin 3 → ℂ) : ℂ := v 1 * v 2

noncomputable def torusCoefQ (v : Fin 3 → ℂ) : ℂ :=
  v 1 * v 0 ^ 2 + 2 * v 1 ^ 2 * v 2 - v 2 ^ 3

noncomputable def torusCubic (v : Fin 3 → ℂ) (t : ℂ) : ℂ :=
  t ^ 3 - 3 * torusCoefP v * t - 2 * torusCoefQ v

lemma torusCubic_smul (v : Fin 3 → ℂ) (c t : ℂ) :
    torusCubic (c • v) (c * t) = c ^ 3 * torusCubic v t := by
  simp only [torusCubic, torusCoefP, torusCoefQ, Pi.smul_apply, smul_eq_mul]
  ring

lemma torusNorm_eq_smul (i : Fin 3) (b : TorusBase) (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (hb : b.val = Projectivization.mk ℂ v hv) (hi : v i ≠ 0) :
    torusNorm i b = (v i)⁻¹ • v := by
  funext k
  rw [torusNorm_mk i b v hv hb hi k, div_eq_inv_mul]
  rfl

lemma torusNorm_discr (i : Fin 3) (b : TorusBase) (hb : b ∈ torusBaseChart i) :
    torusCoefQ (torusNorm i b) ^ 2 - torusCoefP (torusNorm i b) ^ 3 ≠ 0 := by
  have h : ∃ v : Fin 3 → ℂ, ∃ hv : v ≠ 0, b.val = Projectivization.mk ℂ v hv :=
    Projectivization.ind (fun v hv => ⟨v, hv, rfl⟩) b.val
  obtain ⟨v, hv, hm⟩ := h
  have hi := (torusBaseChart_mk i v hv b hm).mp hb
  have hn := b.property
  rw [hm, torusComplement_mk v hv] at hn
  unfold torusCoefP torusCoefQ
  rw [← torusCurve_eval]
  rw [torusNorm_eq_smul i b v hv hm hi, torusCurve_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hi)) hn

noncomputable def torusRootVec (v : Fin 3 → ℂ) (t : ℂ) (k : Fin 3) : ℂ :=
  t * (starRingEnd ℂ) (v k) / torusDen v

def TorusRootSpace : Type :=
  {a : TorusBase × (Fin 3 → ℂ) //
    ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0) (t : ℂ), a.1.val = Projectivization.mk ℂ v hv ∧
      torusCubic v t = 0 ∧ a.2 = torusRootVec v t}

noncomputable instance : TopologicalSpace TorusRootSpace := by unfold TorusRootSpace; infer_instance

def torusRootProj (a : TorusRootSpace) : TorusBase := a.val.1

lemma torusRootProj_continuous : Continuous torusRootProj :=
  continuous_fst.comp continuous_subtype_val

noncomputable def torusRootCoord (i : Fin 3) (a : TorusRootSpace) : ℂ :=
  a.val.2 i / torusMat i i (torusRootProj a).val

lemma torusRootCoord_continuousAt (i : Fin 3) (a : TorusRootSpace)
    (ha : torusRootProj a ∈ torusBaseChart i) : ContinuousAt (torusRootCoord i) a :=
  (((continuous_apply i).comp continuous_snd).comp continuous_subtype_val).continuousAt.div
    ((torusMat_continuous i i).comp (continuous_subtype_val.comp torusRootProj_continuous)).continuousAt ha

lemma torusRootCoord_mk (i : Fin 3) (a : TorusRootSpace)
    (v : Fin 3 → ℂ) (hv : v ≠ 0) (t : ℂ) (hm : (torusRootProj a).val = Projectivization.mk ℂ v hv)
    (hw : a.val.2 = torusRootVec v t) (hi : v i ≠ 0) :
    torusRootCoord i a = t / v i := by
  simp only [torusRootCoord, hm, hw, torusRootVec, torusMat_mk, torusMatEntry]
  have hi' : (starRingEnd ℂ) (v i) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hi
  field_simp [hi, hi', torusDen_ne_zero v hv]

lemma torusRootCoord_spec (i : Fin 3) (a : TorusRootSpace)
    (ha : torusRootProj a ∈ torusBaseChart i) :
    torusCubic (torusNorm i (torusRootProj a)) (torusRootCoord i a) = 0 := by
  obtain ⟨v, hv, t, hm, hrt, hw⟩ := a.property
  change (torusRootProj a).val = Projectivization.mk ℂ v hv at hm
  have hi := (torusBaseChart_mk i v hv (torusRootProj a) hm).mp ha
  rw [torusNorm_eq_smul i _ v hv hm hi, torusRootCoord_mk i a v hv t hm hw hi,
    div_eq_inv_mul, torusCubic_smul, hrt, mul_zero]

lemma torusRootCoord_vec (i : Fin 3) (a : TorusRootSpace)
    (ha : torusRootProj a ∈ torusBaseChart i) :
    a.val.2 = fun k => torusRootCoord i a * torusMat i k (torusRootProj a).val := by
  obtain ⟨v, hv, t, hm, hrt, hw⟩ := a.property
  change (torusRootProj a).val = Projectivization.mk ℂ v hv at hm
  have hi := (torusBaseChart_mk i v hv (torusRootProj a) hm).mp ha
  ext k
  rw [torusRootCoord_mk i a v hv t hm hw hi, hw, hm, torusMat_mk]
  dsimp only [torusRootVec, torusMatEntry]
  field_simp [hi, torusDen_ne_zero v hv]

lemma torusRootOf_mem (i : Fin 3) (b : TorusBase) (hb : b ∈ torusBaseChart i)
    (r : ℂ) (hr : torusCubic (torusNorm i b) r = 0) :
    ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0) (t : ℂ), b.val = Projectivization.mk ℂ v hv ∧
      torusCubic v t = 0 ∧ (fun k => r * torusMat i k b.val) = torusRootVec v t := by
  have h : ∃ v : Fin 3 → ℂ, ∃ hv : v ≠ 0, b.val = Projectivization.mk ℂ v hv :=
    Projectivization.ind (fun v hv => ⟨v, hv, rfl⟩) b.val
  obtain ⟨v, hv, hm⟩ := h
  have hi := (torusBaseChart_mk i v hv b hm).mp hb
  refine ⟨v, hv, v i * r, hm, ?_, ?_⟩
  · have hh := torusCubic_smul (torusNorm i b) (v i) r
    rw [hr, mul_zero, torusNorm_eq_smul i b v hv hm hi, smul_smul, mul_inv_cancel₀ hi,
      one_smul] at hh
    exact hh
  · funext k
    rw [hm, torusMat_mk]
    dsimp only [torusRootVec, torusMatEntry]
    ring

noncomputable def torusRootOf (i : Fin 3) (b : TorusBase) (hb : b ∈ torusBaseChart i)
    (r : ℂ) (hr : torusCubic (torusNorm i b) r = 0) : TorusRootSpace :=
  ⟨(b, fun k => r * torusMat i k b.val), torusRootOf_mem i b hb r hr⟩

lemma torusRootOf_proj (i : Fin 3) (b : TorusBase) (hb : b ∈ torusBaseChart i)
    (r : ℂ) (hr : torusCubic (torusNorm i b) r = 0) :
    torusRootProj (torusRootOf i b hb r hr) = b := rfl

lemma torusRootOf_coord (i : Fin 3) (b : TorusBase) (hb : b ∈ torusBaseChart i)
    (r : ℂ) (hr : torusCubic (torusNorm i b) r = 0) :
    torusRootCoord i (torusRootOf i b hb r hr) = r := by
  change r * torusMat i i b.val / torusMat i i b.val = r
  exact mul_div_cancel_right₀ r hb


end

section

open Filter Set
open scoped Topology

noncomputable def torusOmega : ℂ := (-1 + (Real.sqrt 3 : ℝ) * Complex.I) / 2

lemma torusOmega_quadratic : torusOmega ^ 2 + torusOmega + 1 = 0 := by
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hI := Complex.I_sq
  unfold torusOmega
  linear_combination - (1/4 : ℂ) * h +
    (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * hI

lemma torusOmega_cube : torusOmega ^ 3 = 1 := by
  linear_combination (torusOmega - 1) * torusOmega_quadratic

noncomputable def torusCardRoots (u v : ℂ) : Fin 3 → ℂ :=
  ![u + v, torusOmega * u + torusOmega ^ 2 * v, torusOmega ^ 2 * u + torusOmega * v]

lemma torusCardRoots_factor (u v t : ℂ) :
    (t - torusCardRoots u v 0) * (t - torusCardRoots u v 1) * (t - torusCardRoots u v 2) =
      t ^ 3 - 3 * (u * v) * t - (u ^ 3 + v ^ 3) := by
  let a := u + v
  let b := torusOmega * u + torusOmega ^ 2 * v
  let c := torusOmega ^ 2 * u + torusOmega * v
  have hbc : b * c = u ^ 2 + v ^ 2 - u * v := by
    dsimp only [b, c]
    linear_combination (u ^ 2 + v ^ 2 + u * v * torusOmega) * torusOmega_cube +
      (u * v) * torusOmega_quadratic
  have hsum : a + b + c = 0 := by
    dsimp only [a, b, c]
    linear_combination (u + v) * torusOmega_quadratic
  have hpair : a * b + a * c + b * c = -3 * (u * v) := by
    dsimp only [a] at *
    linear_combination (u + v) * hsum + hbc
  have hprod : a * b * c = u ^ 3 + v ^ 3 := by
    dsimp only [a] at *
    linear_combination (u + v) * hbc
  change (t - a) * (t - b) * (t - c) = _
  linear_combination -(t ^ 2) * hsum + t * hpair - hprod

lemma torusCardRoots_eq_zero_iff (u v p q t : ℂ)
    (hp : u * v = p) (hq : u ^ 3 + v ^ 3 = 2 * q) :
    t ^ 3 - 3 * p * t - 2 * q = 0 ↔ ∃ j, t = torusCardRoots u v j := by
  have h := torusCardRoots_factor u v t
  rw [hp, hq] at h
  rw [← h]
  constructor
  · intro ht
    rcases mul_eq_zero.mp ht with ht | ht
    · rcases mul_eq_zero.mp ht with ht | ht
      · exact ⟨0, sub_eq_zero.mp ht⟩
      · exact ⟨1, sub_eq_zero.mp ht⟩
    · exact ⟨2, sub_eq_zero.mp ht⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · rw [show t = torusCardRoots u v 0 from hj, sub_self, zero_mul, zero_mul]
    · rw [show t = torusCardRoots u v 1 from hj, sub_self, mul_zero, zero_mul]
    · rw [show t = torusCardRoots u v 2 from hj, sub_self, mul_zero]

lemma torusCardRoots_injective (u v p q : ℂ)
    (hp : u * v = p) (hq : u ^ 3 + v ^ 3 = 2 * q) (hd : q ^ 2 - p ^ 3 ≠ 0) :
    Function.Injective (torusCardRoots u v) := by
  let r := torusCardRoots u v
  have hS (i : Fin 3) : 3 * (r i)^2 - 3*p ≠ 0 :=
    torusCubic_simple p q (r i) hd ((torusCardRoots_eq_zero_iff u v p q (r i) hp hq).mpr ⟨i, rfl⟩)
  have he (t : ℂ) := torusCardRoots_factor u v t
  simp only [hp, hq] at he
  have H (i j k : Fin 3)
      (hf : ∀ t : ℂ, (t-r i)*(t-r j)*(t-r k) = t^3-3*p*t-2*q)
      (hij : r i = r j) : False := by
    have h := congrArg (fun (f : ℂ → ℂ) => deriv f (r i)) (funext hf)
    have h1 : HasDerivAt (fun t : ℂ => t - r i) 1 (r i) := by
      simpa only [id_eq] using (hasDerivAt_id (r i)).sub_const (r i)
    have h2 : HasDerivAt (fun t : ℂ => t - r k) 1 (r i) := by
      simpa only [id_eq] using (hasDerivAt_id (r i)).sub_const (r k)
    rw [← hij] at h
    have hh1 : deriv (fun t : ℂ => (t - r i) * (t - r i) * (t - r k)) (r i) = 0 := by
      have hh := ((h1.mul h1).mul h2).deriv
      simp at hh
      exact hh
    have hh2 : deriv (fun t : ℂ => t ^ 3 - 3 * p * t - 2 * q) (r i) =
        3 * (r i)^2 - 3*p := by
      have hh := (((hasDerivAt_id (r i)).pow 3).sub
        ((hasDerivAt_id (r i)).const_mul (3*p))).sub_const (2*q)
      simpa [id_eq, Pi.pow_apply, Pi.sub_apply] using hh.deriv
    exact hS i (hh2.symm.trans (h.symm.trans hh1))
  have h01 : r 0 ≠ r 1 := fun h => H 0 1 2 he h
  have h02 : r 0 ≠ r 2 := fun h => H 0 2 1 (fun t => by simpa only [mul_right_comm] using he t) h
  have h12 : r 1 ≠ r 2 := fun h => H 1 2 0 (fun t => by
    rw [mul_comm _ (t-r 0), ← mul_assoc]; exact he t) h
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  · exact (h01 h).elim
  · exact (h02 h).elim
  · exact (h01 h.symm).elim
  · exact (h12 h).elim
  · exact (h02 h.symm).elim
  · exact (h12 h.symm).elim

lemma torusPowerInverse (n : ℕ) (w : ℂ) (hn : n ≠ 0) (hw : w ≠ 0) :
    ∃ g : ℂ → ℂ, g (w ^ n) = w ∧ AnalyticAt ℂ g (w ^ n) ∧
      ∀ᶠ z in 𝓝 (w ^ n), g z ^ n = z := by
  let f : ℂ → ℂ := fun z => z ^ n
  let d : ℂ → ℂ := fun z => (n : ℂ) * z ^ (n - 1)
  have hf (w : ℂ) : HasStrictDerivAt f (d w) w := by
    have h := (hasStrictDerivAt_id w).pow n
    convert h using 1 <;> try rfl
    simp [d, id_eq]
  exact torusAnalyticInverse w hf (by unfold d; fun_prop)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ hw))

lemma torusComplexRoots_near {B : Type*} [TopologicalSpace B] (x : B)
    (p q : B → ℂ) (hp : ∀ᶠ y in 𝓝 x, ContinuousAt p y)
    (hq : ∀ᶠ y in 𝓝 x, ContinuousAt q y) (hd : q x ^ 2 - p x ^ 3 ≠ 0) :
    ∃ r : Fin 3 → B → ℂ, ∀ᶠ y in 𝓝 x,
      (∀ j, ContinuousAt (r j) y) ∧ Function.Injective (fun j => r j y) ∧
      ∀ t : ℂ, t ^ 3 - 3 * p y * t - 2 * q y = 0 ↔ ∃ j, t = r j y := by
  let d (y : B) := q y ^ 2 - p y ^ 3
  have hdcont : ∀ᶠ y in 𝓝 x, ContinuousAt d y := by
    filter_upwards [hp, hq] with y hp hq
    exact (hq.pow 2).sub (hp.pow 3)
  have he : ∃ w : ℂ, w ^ 2 = d x := IsSepClosed.exists_pow_nat_eq (d x) 2
  obtain ⟨s, hs, hsQ⟩ : ∃ s : ℂ, s ^ 2 = d x ∧ q x + s ≠ 0 := by
    obtain ⟨s, hs⟩ := he
    by_cases h : q x + s = 0
    · refine ⟨-s, by simpa using hs, ?_⟩
      intro hh
      have hzero : s = 0 := by linear_combination (h - hh) / 2
      exact hd (by simpa [hzero] using hs.symm)
    · exact ⟨s, hs, h⟩
  have hs0 : s ≠ 0 := fun h => hd (by simpa [h] using hs.symm)
  obtain ⟨gs, hgsv, hgs, hgss⟩ := torusPowerInverse 2 s (by decide) hs0
  rw [hs] at hgsv hgs hgss
  let S := gs ∘ d
  have hS : S x = s := hgsv
  have hScont : ∀ᶠ y in 𝓝 x, ContinuousAt S y := by
    have h := hdcont.self_of_nhds.eventually hgs.eventually_analyticAt
    filter_upwards [h, hdcont] with y hg hy
    exact hg.continuousAt.comp hy
  let Q (y : B) := q y + S y
  have hQ : Q x = q x + s := congrArg (q x + ·) hS
  have hQcont : ∀ᶠ y in 𝓝 x, ContinuousAt Q y := by
    filter_upwards [hq, hScont] with y hy hS
    exact hy.add hS
  obtain ⟨u0, hu0⟩ : ∃ u : ℂ, u ^ 3 = Q x := IsSepClosed.exists_pow_nat_eq (Q x) 3
  have hux : u0 ≠ 0 := fun h => hsQ (by rw [← hQ, ← hu0, h]; norm_num)
  obtain ⟨gu, hguv, hgu, hgus⟩ := torusPowerInverse 3 u0 (by decide) hux
  rw [hu0] at hguv hgu hgus
  let U := gu ∘ Q
  let V (y : B) := p y / U y
  have hUcont : ∀ᶠ y in 𝓝 x, ContinuousAt U y := by
    have h := hQcont.self_of_nhds.eventually hgu.eventually_analyticAt
    filter_upwards [h, hQcont] with y hg hy
    exact hg.continuousAt.comp hy
  have hUne : ∀ᶠ y in 𝓝 x, U y ≠ 0 :=
    hUcont.self_of_nhds.eventually_ne (show U x ≠ 0 from ne_of_eq_of_ne hguv hux)
  refine ⟨fun j y => torusCardRoots (U y) (V y) j, ?_⟩
  filter_upwards [hp, hUcont, hUne, hdcont.self_of_nhds.eventually hgss,
    hQcont.self_of_nhds.eventually hgus, hdcont.self_of_nhds.eventually_ne hd] with
    y hpy hU hUn hS2 hU3 hdy
  have hS2' : S y ^ 2 = q y ^ 2 - p y ^ 3 := hS2
  have hU3' : U y ^ 3 = q y + S y := hU3
  have hV : ContinuousAt V y := hpy.div hU hUn
  have hp' : U y * V y = p y := by dsimp [V]; field_simp
  have hV3 : V y ^ 3 = q y - S y := by
    dsimp only [V]
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 3 hUn)).mpr
    rw [hU3']
    linear_combination hS2'
  have hq' : U y ^ 3 + V y ^ 3 = 2 * q y := by rw [hU3', hV3]; ring
  refine ⟨?_, torusCardRoots_injective _ _ _ _ hp' hq' hdy,
    fun t => torusCardRoots_eq_zero_iff _ _ _ _ t hp' hq'⟩
  intro j
  fin_cases j
  · exact hU.add hV
  · exact (continuousAt_const.mul hU).add (continuousAt_const.mul hV)
  · exact (continuousAt_const.mul hU).add (continuousAt_const.mul hV)

end

section

open Filter Set Topology
open scoped Topology

noncomputable local instance : TopologicalSpace ComplexProjectivePlane :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

lemma torusRootTrivialization (b : TorusBase) :
    ∃ e : Bundle.Trivialization (Fin 3) torusRootProj, b ∈ e.baseSet := by
  classical
  obtain ⟨i, hi⟩ := torusBaseChart_exists b
  let p (a : TorusBase) := torusCoefP (torusNorm i a)
  let q (a : TorusBase) := torusCoefQ (torusNorm i a)
  have hc : ∀ᶠ a in 𝓝 b, a ∈ torusBaseChart i :=
    (torusBaseChart_open i).eventually_mem hi
  have hp : ∀ᶠ a in 𝓝 b, ContinuousAt p a := by
    filter_upwards [hc] with a ha
    exact (torusNorm_continuousAt i 1 a ha).mul (torusNorm_continuousAt i 2 a ha)
  have hq : ∀ᶠ a in 𝓝 b, ContinuousAt q a := by
    filter_upwards [hc] with a ha
    have h0 := torusNorm_continuousAt i 0 a ha
    have h1 := torusNorm_continuousAt i 1 a ha
    have h2 := torusNorm_continuousAt i 2 a ha
    exact ((h1.mul (h0.pow 2)).add ((continuousAt_const.mul (h1.pow 2)).mul h2)).sub (h2.pow 3)
  obtain ⟨r, hr⟩ := torusComplexRoots_near b p q hp hq (torusNorm_discr i b hi)
  obtain ⟨U, hU, hUo, hb⟩ := eventually_nhds_iff.mp (hc.and hr)
  have hchart (a : TorusBase) (ha : a ∈ U) : a ∈ torusBaseChart i := (hU a ha).1
  have hroots (a : TorusBase) (ha : a ∈ U) (t : ℂ) :
      torusCubic (torusNorm i a) t = 0 ↔ ∃ j, t = r j a := (hU a ha).2.2.2 t
  have hspec (e : TorusRootSpace) (he : torusRootProj e ∈ U) :
      ∃ j, torusRootCoord i e = r j (torusRootProj e) :=
    (hroots _ he _).mp (torusRootCoord_spec i e (hchart _ he))
  let label (e : TorusRootSpace) : Fin 3 :=
    if h : torusRootProj e ∈ U then Classical.choose (hspec e h) else 0
  have hlab (e : TorusRootSpace) (he : torusRootProj e ∈ U) :
      torusRootCoord i e = r (label e) (torusRootProj e) := by
    dsimp only [label]
    rw [dif_pos he]
    exact Classical.choose_spec (hspec e he)
  have hlabel_unique (e : TorusRootSpace) (he : torusRootProj e ∈ U) (j : Fin 3)
      (hj : torusRootCoord i e = r j (torusRootProj e)) : label e = j :=
    (hU _ he).2.2.1 ((hlab e he).symm.trans hj)
  have hroot (a : TorusBase) (ha : a ∈ U) (j : Fin 3) :
      torusCubic (torusNorm i a) (r j a) = 0 := (hroots a ha _).mpr ⟨j, rfl⟩
  let fallback := torusRootOf i b (hchart b hb) (r 0 b) (hroot b hb 0)
  let join (w : TorusBase × Fin 3) : TorusRootSpace :=
    if h : w.1 ∈ U then torusRootOf i w.1 (hchart w.1 h) (r w.2 w.1) (hroot w.1 h w.2)
    else fallback
  have hjoin (w : TorusBase × Fin 3) (hw : w.1 ∈ U) :
      join w = torusRootOf i w.1 (hchart w.1 hw) (r w.2 w.1) (hroot w.1 hw w.2) := by
    simp [join, hw]
  have hlabel_cont (e : TorusRootSpace) (he : torusRootProj e ∈ U) : ContinuousAt label e := by
    have hmem : ∀ᶠ w in 𝓝 e, torusRootProj w ∈ U :=
      (hUo.preimage torusRootProj_continuous).eventually_mem he
    have hEq (j : Fin 3) : ∀ᶠ w in 𝓝 e, label w = j → label e = j := by
      by_cases hj : label e = j
      · exact Eventually.of_forall (fun _ _ => hj)
      have hne : torusRootCoord i e - r j (torusRootProj e) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hj (hlabel_unique e he j h))
      have hcon : ContinuousAt (fun w => torusRootCoord i w - r j (torusRootProj w)) e :=
        (torusRootCoord_continuousAt i e (hchart _ he)).sub
          (((hU _ he).2.1 j).comp torusRootProj_continuous.continuousAt)
      filter_upwards [hmem, hcon.eventually_ne hne] with w hw hn hjw
      exact (hn (sub_eq_zero.mpr ((hlab w hw).trans (congrArg (fun k => r k _) hjw)))).elim
    have hloc : ∀ᶠ w in 𝓝 e, label w = label e := by
      filter_upwards [hEq 0, hEq 1, hEq 2] with w h0 h1 h2
      have hw : label w = 0 ∨ label w = 1 ∨ label w = 2 := by
        generalize label w = j
        fin_cases j <;> decide
      rcases hw with h | h | h
      · exact h.trans (h0 h).symm
      · exact h.trans (h1 h).symm
      · exact h.trans (h2 h).symm
    exact (tendsto_const_nhds : Tendsto (fun _ : TorusRootSpace => label e) (𝓝 e) (𝓝 (label e))).congr'
      (hloc.mono (fun _ h => h.symm))
  have hjoin_cont (w : TorusBase × Fin 3) (hw : w.1 ∈ U) : ContinuousAt join w := by
    have hmem : ∀ᶠ w' in 𝓝 w, w'.1 ∈ U :=
      (hUo.preimage continuous_fst).eventually_mem hw
    have hidx : ∀ᶠ w' : TorusBase × Fin 3 in 𝓝 w, w'.2 = w.2 :=
      (isOpen_discrete {w.2}).preimage continuous_snd |>.eventually_mem (Set.mem_singleton _)
    let f (w' : TorusBase × Fin 3) : TorusBase × (Fin 3 → ℂ) :=
      (w'.1, fun k => r w.2 w'.1 * torusMat i k w'.1.val)
    have hfc : ContinuousAt f w := by
      refine continuous_fst.continuousAt.prodMk (continuousAt_pi.mpr fun k => ?_)
      exact (((hU _ hw).2.1 w.2).comp continuous_fst.continuousAt).mul
        ((torusMat_continuous i k).comp (continuous_subtype_val.comp continuous_fst)).continuousAt
    have heq : ∀ᶠ w' in 𝓝 w, f w' = (join w').val := by
      filter_upwards [hmem, hidx] with w' hmem hidx
      rw [hjoin w' hmem]
      exact Prod.ext rfl (funext fun k => congrArg (fun j => r j w'.1 * torusMat i k w'.1.val) hidx.symm)
    have hfw : f w = (join w).val := heq.self_of_nhds
    change Tendsto join (𝓝 w) (𝓝 (join w))
    rw [show 𝓝 (join w) = comap Subtype.val (𝓝 (join w).val) from
      nhds_subtype_eq_comap (x := (join w).val) (h := (join w).property)]
    apply tendsto_comap_iff.mpr
    change Tendsto (fun w' => (join w').val) (𝓝 w) (𝓝 (join w).val)
    rw [← hfw]
    exact (show Tendsto f (𝓝 w) (𝓝 (f w)) from hfc).congr' heq
  let e : Bundle.Trivialization (Fin 3) torusRootProj :=
    { toFun := fun a => (torusRootProj a, label a)
      invFun := join
      source := torusRootProj ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun a ha => ⟨ha, Set.mem_univ _⟩
      map_target' := by
        rintro w ⟨hw, -⟩
        change torusRootProj (join w) ∈ U
        rw [hjoin w hw, torusRootOf_proj]
        exact hw
      left_inv' := by
        intro a ha
        change torusRootProj a ∈ U at ha
        rw [hjoin (torusRootProj a, label a) ha]
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change (fun k => r (label a) (torusRootProj a) * torusMat i k (torusRootProj a).val) = a.val.2
        rw [← hlab a ha, ← torusRootCoord_vec i a (hchart _ ha)]
      right_inv' := by
        rintro w ⟨hw, -⟩
        rw [hjoin w hw, torusRootOf_proj]
        refine Prod.ext rfl ?_
        let a := torusRootOf i w.1 (hchart _ hw) (r w.2 w.1) (hroot _ hw w.2)
        exact hlabel_unique a (show torusRootProj a ∈ U from hw) w.2
          (torusRootOf_coord i w.1 (hchart _ hw) _ _)
      continuousOn_toFun := by
        intro a ha
        exact (torusRootProj_continuous.continuousAt.prodMk (hlabel_cont a ha)).continuousWithinAt
      continuousOn_invFun := fun w hw => (hjoin_cont w hw.1).continuousWithinAt
      open_source := hUo.preimage torusRootProj_continuous
      open_target := hUo.prod isOpen_univ
      baseSet := U
      open_baseSet := hUo
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  exact ⟨e, hb⟩

lemma torusRootCovering : IsCoveringMap torusRootProj := by
  classical
  choose e he using torusRootTrivialization
  exact IsCoveringMap.mk torusRootProj (fun _ => Fin 3) e he

end

section

open Filter Set Topology
open scoped Topology

noncomputable local instance : TopologicalSpace ComplexProjectivePlane :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

abbrev TorusParam :=
  {u : ℂ // (1/2 : ℝ) < ‖u‖ ∧ ‖u‖ < 2 ∧ u ^ 6 ≠ 1}

lemma torusParam_norm_pos (u : TorusParam) : 0 < ‖u.val‖ :=
  lt_trans (by norm_num : (0 : ℝ) < 1 / 2) u.property.1

lemma torusParam_ne_zero (u : TorusParam) : u.val ≠ 0 := norm_pos_iff.mp (torusParam_norm_pos u)

noncomputable def torusParamC (u : ℂ) : ℂ := (u ^ 3 + u⁻¹ ^ 3) / 2

lemma torusParamC_norm (u : TorusParam) : ‖torusParamC u.val‖ < 8 := by
  have inv_lt : ‖u.val⁻¹‖ < 2 := by
    rw [norm_inv, inv_eq_one_div, div_lt_iff₀ (torusParam_norm_pos u)]
    linarith [u.property.1]
  have h1 : ‖u.val‖ ^ 3 < (2 : ℝ) ^ 3 := by gcongr; exact u.property.2.1
  have h2 : ‖u.val⁻¹‖ ^ 3 < (2 : ℝ) ^ 3 := by gcongr
  unfold torusParamC
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hab := norm_add_le (u.val ^ 3) (u.val⁻¹ ^ 3)
  rw [norm_pow, norm_pow] at hab
  linarith

lemma torusParamC_discr (u : TorusParam) : torusParamC u.val ^ 2 - 1 ≠ 0 := by
  intro h
  have he := torusCubic_discriminant u.val (torusParam_ne_zero u)
  change torusParamC u.val ^ 2 - 1 = _ at he
  rw [h] at he
  have h0 := (mul_eq_zero.mp (by simpa only [pow_two] using he.symm)).elim id id
  have h1 : u.val ^ 3 = u.val⁻¹ ^ 3 := by
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (by norm_num))
  apply u.property.2.2
  calc
    u.val ^ 6 = u.val ^ 3 * u.val ^ 3 := by ring
    _ = u.val ^ 3 * u.val⁻¹ ^ 3 := congrArg (u.val ^ 3 * ·) h1
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (torusParam_ne_zero u), one_pow]

noncomputable def torusParamRad (u : TorusParam) : ℂ := 4064 + 64 * torusParamC u.val

lemma torusParamRad_re (u : TorusParam) : 0 < (torusParamRad u).re := by
  have h := torusParamC_norm u
  have hre := (abs_le.mp (Complex.abs_re_le_norm (torusParamC u.val))).1
  dsimp only [torusParamRad]
  norm_num [Complex.add_re, Complex.mul_re]
  linarith

lemma torusParamRad_ne (u : TorusParam) : torusParamRad u ≠ 0 := by
  intro h
  have h' := torusParamRad_re u
  rw [h, Complex.zero_re] at h'
  exact (lt_irrefl _ h')

noncomputable def torusParamZ (u : TorusParam) : ℂ :=
  Complex.exp (Complex.log (torusParamRad u) / 2)

lemma torusParamZ_sq (u : TorusParam) : torusParamZ u ^ 2 = torusParamRad u := by
  rw [torusParamZ, pow_two, ← Complex.exp_add, show
    Complex.log (torusParamRad u) / 2 + Complex.log (torusParamRad u) / 2 =
      Complex.log (torusParamRad u) by ring, Complex.exp_log (torusParamRad_ne u)]

lemma torusParamC_continuous : Continuous (fun u : TorusParam => torusParamC u.val) := by
  have h := (continuous_subtype_val : Continuous (Subtype.val : TorusParam → ℂ))
  exact ((h.pow 3).add ((h.inv₀ torusParam_ne_zero).pow 3)).div_const _

lemma torusParamRad_continuous : Continuous torusParamRad :=
  continuous_const.add (continuous_const.mul torusParamC_continuous)

lemma torusParamZ_continuous : Continuous torusParamZ := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hmem : torusParamRad u ∈ Complex.slitPlane :=
    by rw [Complex.slitPlane_eq_union]; exact Or.inl (torusParamRad_re u)
  have hl : ContinuousAt Complex.log (torusParamRad u) := continuousAt_clog hmem
  exact Complex.continuous_exp.continuousAt.comp
    ((hl.comp torusParamRad_continuous.continuousAt).div_const _)

noncomputable def torusParamVec (u : TorusParam) : Fin 3 → ℂ := ![torusParamZ u, 1, 16]

lemma torusParamVec_ne (u : TorusParam) : torusParamVec u ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 1)

lemma torusParamVec_P (u : TorusParam) : torusCoefP (torusParamVec u) = 16 := by
  change (1 : ℂ) * 16 = 16
  simp

lemma torusParamVec_Q (u : TorusParam) : torusCoefQ (torusParamVec u) = 64 * torusParamC u.val := by
  change (1 : ℂ) * torusParamZ u ^ 2 + 2 * 1 ^ 2 * 16 - 16 ^ 3 = _
  rw [torusParamZ_sq, torusParamRad]
  ring

lemma torusParamVec_discr (u : TorusParam) : torusCurve.eval (torusParamVec u) ≠ 0 := by
  have h : torusCurve.eval (torusParamVec u) =
      torusCoefQ (torusParamVec u) ^ 2 - torusCoefP (torusParamVec u) ^ 3 := torusCurve_eval _
  rw [h, torusParamVec_P, torusParamVec_Q, show (64 * torusParamC u.val) ^ 2 - (16 : ℂ) ^ 3 =
    4096 * (torusParamC u.val ^ 2 - 1) by ring]
  exact mul_ne_zero (by norm_num) (torusParamC_discr u)

noncomputable def torusParamBase (u : TorusParam) : TorusBase :=
  ⟨Projectivization.mk ℂ (torusParamVec u) (torusParamVec_ne u),
    (torusComplement_mk _ _).mpr (torusParamVec_discr u)⟩

lemma torusParamBase_continuous : Continuous torusParamBase := by
  have hv : Continuous torusParamVec := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact torusParamZ_continuous
    · exact continuous_const
    · exact continuous_const
  have hsub : Continuous (fun u => (⟨torusParamVec u, torusParamVec_ne u⟩ :
    {v : Fin 3 → ℂ // v ≠ 0})) := hv.subtype_mk _
  exact (continuous_coinduced_rng.comp hsub).subtype_mk _

lemma torusParamBase_eq (u v : TorusParam) (h : torusParamC u.val = torusParamC v.val) :
    torusParamBase u = torusParamBase v := by
  have hZ : torusParamZ u = torusParamZ v := by
    unfold torusParamZ torusParamRad
    rw [h]
  have hV : torusParamVec u = torusParamVec v := by simp [torusParamVec, hZ]
  apply Subtype.ext
  exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by simpa using hV.symm⟩

lemma torusParamChart (u : TorusParam) : torusParamBase u ∈ torusBaseChart 1 :=
  (torusBaseChart_mk 1 (torusParamVec u) (torusParamVec_ne u) (torusParamBase u) rfl).mpr
    (show (1 : ℂ) ≠ 0 from one_ne_zero)

lemma torusParamNorm (u : TorusParam) : torusNorm 1 (torusParamBase u) = torusParamVec u := by
  funext k
  rw [torusNorm_mk 1 (torusParamBase u) (torusParamVec u) (torusParamVec_ne u) rfl
    (show (1 : ℂ) ≠ 0 from one_ne_zero) k]
  change torusParamVec u k / 1 = _
  rw [div_one]

noncomputable def torusParamValue (j : Fin 3) (u : TorusParam) : ℂ :=
  4 * torusCardRoots u.val u.val⁻¹ j

lemma torusParamValue_spec (j : Fin 3) (u : TorusParam) :
    torusCubic (torusNorm 1 (torusParamBase u)) (torusParamValue j u) = 0 := by
  have h := (torusCardRoots_eq_zero_iff u.val u.val⁻¹ 1 (torusParamC u.val)
    (torusCardRoots u.val u.val⁻¹ j) (mul_inv_cancel₀ (torusParam_ne_zero u))
    (by unfold torusParamC; ring)).mpr ⟨j, rfl⟩
  rw [torusParamNorm, torusCubic, torusParamVec_P, torusParamVec_Q]
  unfold torusParamValue
  linear_combination 64 * h

lemma torusParamValue_continuous (j : Fin 3) : Continuous (torusParamValue j) := by
  have h := (continuous_subtype_val : Continuous (Subtype.val : TorusParam → ℂ))
  have hi := h.inv₀ torusParam_ne_zero
  fin_cases j
  · exact continuous_const.mul (h.add hi)
  · exact continuous_const.mul ((continuous_const.mul h).add (continuous_const.mul hi))
  · exact continuous_const.mul ((continuous_const.mul h).add (continuous_const.mul hi))

noncomputable def torusParamLift (j : Fin 3) (u : TorusParam) : TorusRootSpace :=
  torusRootOf 1 (torusParamBase u) (torusParamChart u) (torusParamValue j u)
    (torusParamValue_spec j u)

lemma torusParamLift_continuous (j : Fin 3) : Continuous (torusParamLift j) := by
  have hv : Continuous (fun u => (torusParamBase u, fun k =>
      torusParamValue j u * torusMat 1 k (torusParamBase u).val)) :=
    torusParamBase_continuous.prodMk (continuous_pi fun k => (torusParamValue_continuous j).mul
      ((torusMat_continuous 1 k).comp (continuous_subtype_val.comp torusParamBase_continuous)))
  exact hv.subtype_mk _

end

section

open Filter Set Topology
open scoped Topology

noncomputable local instance : TopologicalSpace ComplexProjectivePlane :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

lemma torusOmega_norm : ‖torusOmega‖ = 1 := by
  have h := congrArg (fun z : ℂ => ‖z‖) torusOmega_cube
  simp only [norm_pow, norm_one] at h
  have he : (‖torusOmega‖-1) * (‖torusOmega‖^2 + ‖torusOmega‖ + 1) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (ne_of_gt (by positivity)))

lemma torusParam_outer_mem (u : ℂ) (h : ‖u‖ = 3/2) :
    (1/2 : ℝ) < ‖u‖ ∧ ‖u‖ < 2 ∧ u ^ 6 ≠ 1 := by
  refine ⟨by rw [h]; norm_num, by rw [h]; norm_num, ?_⟩
  intro he
  have hh := congrArg (fun z : ℂ => ‖z‖) he
  norm_num [norm_pow, h] at hh

lemma torusParam_outer_path (u v : TorusParam) (hu : ‖u.val‖ = 3/2) (hv : ‖v.val‖ = 3/2) :
    Nonempty (Path u v) := by
  have hc : IsPathConnected (Metric.sphere (0 : ℂ) (3/2)) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ (by norm_num)
  have hm (w : ℂ) (hw : ‖w‖ = 3/2) : w ∈ Metric.sphere (0 : ℂ) (3/2) := by
    simpa [Metric.mem_sphere, dist_zero_right] using hw
  let j := hc.joinedIn _ (hm _ hu) _ (hm _ hv)
  let f (t : ↑unitInterval) : TorusParam := ⟨j.somePath t,
    torusParam_outer_mem _ (by simpa [Metric.mem_sphere, dist_zero_right] using j.somePath_mem t)⟩
  have hf : Continuous f := j.somePath.continuous.subtype_mk _
  refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩⟩
  · exact Subtype.ext j.somePath.source
  · exact Subtype.ext j.somePath.target

noncomputable def torusStart : TorusParam :=
  ⟨(3/2 : ℂ) * Complex.I, torusParam_outer_mem _ (by norm_num [norm_mul, Complex.norm_I])⟩

lemma torusStart_norm : ‖torusStart.val‖ = 3/2 := by norm_num [torusStart, norm_mul, Complex.norm_I]

noncomputable def torusTurn : TorusParam :=
  ⟨torusOmega * torusStart.val, torusParam_outer_mem _
    (by rw [norm_mul, torusOmega_norm, one_mul, torusStart_norm])⟩

lemma torusTurn_norm : ‖torusTurn.val‖ = 3/2 := by
  change ‖torusOmega * torusStart.val‖ = _
  rw [norm_mul, torusOmega_norm, one_mul, torusStart_norm]

noncomputable def torusNegI (r : ℝ) (hr : (1/2 : ℝ) < r) (hr' : r < 2) : TorusParam := by
  have hp : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr
  have hn : ‖-(r : ℂ) * Complex.I‖ = r := by
    simp [Complex.norm_I, abs_of_pos hp]
  refine ⟨-(r : ℂ) * Complex.I, by rw [hn]; exact hr, by rw [hn]; exact hr', ?_⟩
  intro h
  have hI : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hneg : (-(r : ℂ)) ^ 6 = (r : ℂ) ^ 6 := (show Even (6 : ℕ) by decide).neg_pow _
  rw [mul_pow, hI, hneg] at h
  have hh := congrArg Complex.re h
  simp only [mul_neg, mul_one, Complex.neg_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hh
  have hn := pow_nonneg (le_of_lt hp) 6
  linarith

noncomputable def torusOpposite : TorusParam := torusNegI (3/2) (by norm_num) (by norm_num)

noncomputable def torusReflect : TorusParam := torusNegI (2/3) (by norm_num) (by norm_num)

lemma torusOpposite_norm : ‖torusOpposite.val‖ = 3/2 := by
  change ‖-((3/2 : ℝ) : ℂ) * Complex.I‖ = _
  norm_num [norm_mul, Complex.norm_I]

lemma torusReflect_eq : torusReflect.val = torusStart.val⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  change (3/2 : ℂ) * Complex.I * (-((2/3 : ℝ) : ℂ) * Complex.I) = 1
  push_cast
  linear_combination -Complex.I_sq

lemma torusRadial_path : Nonempty (Path torusOpposite torusReflect) := by
  let r (t : ↑unitInterval) : ℝ := (3/2) - (5/6) * t.val
  have hlow (t : ↑unitInterval) : (1/2 : ℝ) < r t := by
    dsimp [r]
    linarith [unitInterval.le_one t]
  have hhigh (t : ↑unitInterval) : r t < 2 := by
    dsimp [r]
    linarith [unitInterval.nonneg t]
  let f (t : ↑unitInterval) : TorusParam := torusNegI (r t) (hlow t) (hhigh t)
  have hf : Continuous (fun t => (f t).val) := by
    change Continuous (fun t => -(r t : ℂ) * Complex.I)
    dsimp [r]
    fun_prop
  refine ⟨⟨⟨f, hf.subtype_mk _⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    change -(r 0 : ℂ) * Complex.I = -((3/2 : ℝ) : ℂ) * Complex.I
    norm_num [r]
  · apply Subtype.ext
    change -(r 1 : ℂ) * Complex.I = -((2/3 : ℝ) : ℂ) * Complex.I
    norm_num [r]

lemma torusTurn_path : Nonempty (Path torusStart torusTurn) :=
  torusParam_outer_path torusStart torusTurn torusStart_norm torusTurn_norm

lemma torusReflect_path : Nonempty (Path torusStart torusReflect) := by
  obtain ⟨p⟩ := torusParam_outer_path torusStart torusOpposite torusStart_norm torusOpposite_norm
  obtain ⟨q⟩ := torusRadial_path
  exact ⟨p.trans q⟩

lemma torusTurn_inv : torusTurn.val⁻¹ = torusOmega ^ 2 * torusStart.val⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  change (torusOmega * torusStart.val) * (torusOmega ^ 2 * torusStart.val⁻¹) = 1
  calc
    _ = torusOmega ^ 3 * (torusStart.val * torusStart.val⁻¹) := by ring
    _ = 1 := by rw [torusOmega_cube, mul_inv_cancel₀ (torusParam_ne_zero torusStart), one_mul]

lemma torusTurn_base : torusParamBase torusTurn = torusParamBase torusStart := by
  apply torusParamBase_eq
  unfold torusParamC
  rw [torusTurn_inv, show torusTurn.val = torusOmega * torusStart.val from rfl, mul_pow, mul_pow,
    torusOmega_cube, show (torusOmega ^ 2) ^ 3 = (torusOmega ^ 3) ^ 2 by ring, torusOmega_cube]
  simp

lemma torusReflect_base : torusParamBase torusReflect = torusParamBase torusStart := by
  apply torusParamBase_eq
  unfold torusParamC
  rw [torusReflect_eq, inv_inv, add_comm]

lemma torusParamLift_eq (j k : Fin 3) (u v : TorusParam)
    (hb : torusParamBase u = torusParamBase v) (hr : torusParamValue j u = torusParamValue k v) :
    torusParamLift j u = torusParamLift k v := by
  apply Subtype.ext
  refine Prod.ext hb ?_
  change (fun l => torusParamValue j u * torusMat 1 l (torusParamBase u).val) =
    (fun l => torusParamValue k v * torusMat 1 l (torusParamBase v).val)
  rw [hb, hr]

lemma torusTurn_lift : torusParamLift 0 torusTurn = torusParamLift 1 torusStart := by
  apply torusParamLift_eq _ _ _ _ torusTurn_base
  change 4 * (torusTurn.val + torusTurn.val⁻¹) =
    4 * (torusOmega * torusStart.val + torusOmega ^ 2 * torusStart.val⁻¹)
  rw [torusTurn_inv]
  rfl

lemma torusReflect_lift_zero : torusParamLift 0 torusReflect = torusParamLift 0 torusStart := by
  apply torusParamLift_eq _ _ _ _ torusReflect_base
  change 4 * (torusReflect.val + torusReflect.val⁻¹) = 4 * (torusStart.val + torusStart.val⁻¹)
  rw [torusReflect_eq, inv_inv, add_comm]

lemma torusReflect_lift_one : torusParamLift 1 torusReflect = torusParamLift 2 torusStart := by
  apply torusParamLift_eq _ _ _ _ torusReflect_base
  change 4 * (torusOmega * torusReflect.val + torusOmega ^ 2 * torusReflect.val⁻¹) =
    4 * (torusOmega ^ 2 * torusStart.val + torusOmega * torusStart.val⁻¹)
  rw [torusReflect_eq, inv_inv, add_comm]

lemma torusParamLift_injective (u : TorusParam) : Function.Injective (fun j => torusParamLift j u) := by
  have ht := torusCardRoots_injective u.val u.val⁻¹ 1 (torusParamC u.val)
    (mul_inv_cancel₀ (torusParam_ne_zero u)) (by unfold torusParamC; ring)
    (by simpa using torusParamC_discr u)
  intro j k h
  apply ht
  have hh := congrArg (torusRootCoord 1) h
  change torusRootCoord 1 (torusParamLift j u) = torusRootCoord 1 (torusParamLift k u) at hh
  simp only [torusParamLift, torusRootOf_coord, torusParamValue] at hh
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hh

noncomputable def torusCoverLoop {u v : TorusParam} (γ : Path u v)
    (hv : torusParamBase v = torusParamBase u) : Path (torusParamBase u) (torusParamBase u) :=
  (γ.map torusParamBase_continuous).cast rfl hv.symm

lemma torusCoverLoop_action {u v : TorusParam} (γ : Path u v) (hv : torusParamBase v = torusParamBase u)
    (j : Fin 3) :
    (torusRootCovering.monodromy (Path.Homotopic.Quotient.mk (torusCoverLoop γ hv))
      (⟨torusParamLift j u, rfl⟩ : torusRootProj ⁻¹' {torusParamBase u})).val =
        torusParamLift j v := by
  let δ := torusCoverLoop γ hv
  let Γ := (γ.map (torusParamLift_continuous j)).toContinuousMap
  have h0 : δ.toContinuousMap 0 = torusRootProj (torusParamLift j u) := δ.source
  have hΓ : Γ = torusRootCovering.liftPath δ.toContinuousMap (torusParamLift j u) h0 :=
    (torusRootCovering.eq_liftPath_iff' h0).mpr ⟨rfl, (γ.map (torusParamLift_continuous j)).source⟩
  change (torusRootCovering.liftPath δ.toContinuousMap (torusParamLift j u) h0) 1 = _
  rw [← hΓ]
  exact (γ.map (torusParamLift_continuous j)).target

lemma torusComplement_nonabelian :
    ∃ x : TorusBase, ¬ IsMulCommutative (FundamentalGroup TorusBase x) := by
  obtain ⟨p⟩ := torusReflect_path
  obtain ⟨q⟩ := torusTurn_path
  let x := torusParamBase torusStart
  let s (j : Fin 3) : torusRootProj ⁻¹' {x} := ⟨torusParamLift j torusStart, rfl⟩
  let α : FundamentalGroup TorusBase x := Path.Homotopic.Quotient.mk (torusCoverLoop p torusReflect_base)
  let β : FundamentalGroup TorusBase x := Path.Homotopic.Quotient.mk (torusCoverLoop q torusTurn_base)
  refine ⟨x, torusNonabelian_of_cover torusRootCovering x (s 0) (s 1) α β ?_ ?_ ?_⟩
  · apply Subtype.ext
    exact (torusCoverLoop_action p torusReflect_base 0).trans torusReflect_lift_zero
  · apply Subtype.ext
    exact (torusCoverLoop_action q torusTurn_base 0).trans torusTurn_lift
  · intro h
    have hh := congrArg Subtype.val h
    have hz := (torusCoverLoop_action p torusReflect_base 1).trans torusReflect_lift_one
    have hbad : (2 : Fin 3) = 1 := torusParamLift_injective torusStart (hz.symm.trans hh)
    exact (by decide : (2 : Fin 3) ≠ 1) hbad

end

theorem OMA.solution : @OMA.S_mo_431114.claim := by
  refine ⟨torusCurve, torusCurve_irred, ?_, torusCurve_smoothBranches, torusComplement_nonabelian⟩
  rw [torusCurve_degree.totalDegree torusCurve_ne_zero]
  exact torusCurve_degree
