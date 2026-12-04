module

public import Mathlib

/-!
# A Noetherianity counterexample for the degree-zero Witt enveloping algebra

The degree-zero subalgebra of the universal enveloping algebra of the complex Witt algebra of polynomial vector fields on the line fails to be both left and right Noetherian because it has an infinite strictly increasing chain of left ideals.

Mathematical source: https://arxiv.org/abs/2510.00756
-/

@[expose] public section

/-!
# Noetherianity of the degree zero part of the enveloping algebra of the Witt algebra

Source: https://arxiv.org/abs/2510.00756

Credit: Sudharsan Rajendiran

arXiv:2510.00756 (orbit homomorphisms for the Witt algebra). The abstract proves that the
degree zero subring of the image B_n of the n-th orbit homomorphism is left and right Noetherian,
and conjectures that the same holds for U(W_{≥ -1}): the degree zero subring of the universal
enveloping algebra of the Witt algebra W_{≥ -1} is left and right Noetherian.

Conventions: W_{≥ -1} is the Lie algebra of algebraic vector fields on the line, i.e. the
Lie algebra of ℂ-derivations of ℂ[t], with basis e_n = t^(n+1) d/dt (n ≥ -1) and
[e_m, e_n] = (n - m) e_(m+n). The grading of U(W_{≥ -1}) gives e_n degree n; the degree n part
is exactly the n-eigenspace of the commutator with e_0 = t d/dt (in characteristic zero), so the
degree zero subring is the centralizer of e_0 in U(W_{≥ -1}). Left Noetherian is
IsNoetherianRing; right Noetherian is IsNoetherianRing of the opposite ring.
-/

namespace OMA.S_arxiv_2510_00756

open Polynomial

/-- The Witt algebra W_{≥ -1}: derivations of the polynomial ring ℂ[t]. -/
abbrev Witt : Type := Derivation ℂ ℂ[X] ℂ[X]

/-- The universal enveloping algebra U(W_{≥ -1}). -/
abbrev U : Type := UniversalEnvelopingAlgebra ℂ Witt

/-- The Euler vector field e_0 = t d/dt. -/
noncomputable def e0 : Witt := (X : ℂ[X]) • Polynomial.derivative'

/-- The degree zero subring of U(W_{≥ -1}): the centralizer of e_0. -/
noncomputable def degZero : Subalgebra ℂ U :=
  Subalgebra.centralizer ℂ {UniversalEnvelopingAlgebra.ι ℂ e0}

abbrev claim : Prop :=
    IsNoetherianRing degZero ∧ IsNoetherianRing (MulOpposite degZero)

end OMA.S_arxiv_2510_00756

namespace OMA.WittZero

open Polynomial OMA.S_arxiv_2510_00756

-- The two Laurent variables record a base point and the difference of two points.
-- The dual-number coefficient records the first variation of a density parameter.
abbrev R := DualNumber ℂ
abbrev G := ℤ × ℤ
abbrev A := AddMonoidAlgebra R G

noncomputable def mon (a b : ℤ) (r : R) : A := AddMonoidAlgebra.single (a,b) r

lemma mon_mul (a b c d : ℤ) (r s : R) :
    mon a b r * mon c d s = mon (a+c) (b+d) (r*s) :=
  AddMonoidAlgebra.single_mul_single ..

lemma mon_add (a b : ℤ) (r s : R) : mon a b (r+s) = mon a b r + mon a b s :=
  AddMonoidAlgebra.single_add ..

@[simp] lemma mon_zero (a b : ℤ) : mon a b 0 = 0 := AddMonoidAlgebra.single_zero _

lemma mon_smul (a b : ℤ) (r s : R) : r • mon a b s = mon a b (r*s) := by
  simp [mon, AddMonoidAlgebra.smul_single, smul_eq_mul]

noncomputable def xx : A := mon 1 0 1
noncomputable def yy : A := mon 0 1 1
noncomputable def zz : A := xx + yy
noncomputable def yi : A := mon 0 (-1) 1

@[simp] lemma mon_one : mon 0 0 1 = (1 : A) := rfl
@[simp] lemma yi_yy : yi * yy = 1 := by simp [yi, yy, mon_mul]
@[simp] lemma yy_yi : yy * yi = 1 := (mul_comm yy yi).trans yi_yy

lemma mon_ind {P : A → Prop} (p : A)
    (h0 : P 0) (ha : ∀ p q, P p → P q → P (p+q))
    (hm : ∀ a b r, P (mon a b r)) : P p := by
  cases p with
  | ofCoeff p =>
    induction p using Finsupp.induction with
    | zero => exact h0
    | single_add a r q _ _ ih => exact ha _ _ (hm a.1 a.2 r) ih

noncomputable def eulerLin (w : G →+ ℤ) : A →ₗ[R] A :=
  let F : (G →₀ R) →ₗ[R] (G →₀ R) :=
    Finsupp.lsum R (fun a => (Finsupp.lsingle a).comp ((w a : R) • LinearMap.id))
  { toFun := fun p => AddMonoidAlgebra.ofCoeff (F p.coeff)
    map_add' := fun p q => AddMonoidAlgebra.ext (F.map_add p.coeff q.coeff)
    map_smul' := fun r p => AddMonoidAlgebra.ext (F.map_smul r p.coeff) }

@[simp] lemma eulerLin_mon (w : G →+ ℤ) (a b : ℤ) (r : R) :
    eulerLin w (mon a b r) = mon a b ((w (a,b) : R)*r) := by
  apply AddMonoidAlgebra.ext
  change (Finsupp.lsum R (fun a => (Finsupp.lsingle a).comp
    ((w a : R) • LinearMap.id))) (Finsupp.single (a,b) r) = _
  rw [Finsupp.lsum_single]
  rfl

noncomputable def euler (w : G →+ ℤ) : Derivation R A A :=
  Derivation.mk' (eulerLin w) (by
    intro p q
    change eulerLin w (p*q) = p * eulerLin w q + q * eulerLin w p
    induction p using mon_ind with
    | h0 => simp
    | ha p r hp hr => simp only [add_mul, map_add, hp, hr, mul_add]; abel
    | hm a b s =>
      induction q using mon_ind with
      | h0 => simp
      | ha q r hq hr => simp only [mul_add, map_add, hq, hr, add_mul]; abel
      | hm c d t =>
        simp only [mon_mul, eulerLin_mon]
        rw [add_comm c a, add_comm d b, ← mon_add]
        congr 1
        change (↑(w ((a,b)+(c,d))) : R) * (s*t) = _
        rw [map_add, Int.cast_add]
        ring)

noncomputable def dx : Derivation R A A := mon (-1) 0 1 • euler (AddMonoidHom.fst ℤ ℤ)
noncomputable def dy : Derivation R A A := yi • euler (AddMonoidHom.snd ℤ ℤ)

@[simp] lemma dx_mon (a b : ℤ) (r : R) : dx (mon a b r) = mon (a-1) b ((a : R)*r) := by
  change mon (-1) 0 1 * eulerLin _ _ = _
  simp [mon_mul, sub_eq_add_neg, add_comm]

@[simp] lemma dy_mon (a b : ℤ) (r : R) : dy (mon a b r) = mon a (b-1) ((b : R)*r) := by
  change yi * eulerLin _ _ = _
  simp [yi, mon_mul, sub_eq_add_neg, add_comm]

@[simp] lemma dx_xx : dx xx = 1 := by simp [xx]
@[simp] lemma dx_yy : dx yy = 0 := by simp [yy]
@[simp] lemma dy_xx : dy xx = 0 := by simp [xx]
@[simp] lemma dy_yy : dy yy = 1 := by simp [yy]
@[simp] lemma dx_zz : dx zz = 1 := by simp [zz]
@[simp] lemma dy_zz : dy zz = 1 := by simp [zz]

lemma dx_dy (p : A) : dx (dy p) = dy (dx p) := by
  induction p using mon_ind with
  | h0 => simp
  | ha p q hp hq => simp [hp, hq]
  | hm a b r => simp only [dx_mon, dy_mon]; congr 1; ring

noncomputable def ev (z : A) (f : ℂ[X]) : A := Polynomial.aeval z f

lemma d_ev (d : Derivation R A A) (z : A) (f : ℂ[X]) :
    d (ev z f) = d z * ev z f.derivative := by
  let d' : Derivation ℂ A A := Derivation.mk' (d.toLinearMap.restrictScalars ℂ) d.leibniz
  have h := d'.map_aeval f z
  change d (ev z f) = ev z f.derivative * d z at h
  exact h.trans (mul_comm (ev z f.derivative) (d z))

noncomputable def fieldOf (f : ℂ[X]) : Witt := f • Polynomial.derivative'

@[simp] lemma fieldOf_apply (f p : ℂ[X]) : fieldOf f p = f * p.derivative := rfl

lemma fieldOf_X (w : Witt) : fieldOf (w X) = w := by
  apply Polynomial.derivation_ext
  simp

lemma bracket_X (w v : Witt) :
    (⁅w,v⁆ : Witt) X = w X * (v X).derivative - v X * (w X).derivative := by
  change w (v X) - v (w X) = _
  have h (u : Witt) (p : ℂ[X]) : u p = u X * p.derivative :=
    congrArg (fun d : Witt => d p) (fieldOf_X u).symm
  rw [h w (v X), h v (w X)]

@[simp] lemma ev_add (z : A) (f g : ℂ[X]) : ev z (f+g) = ev z f + ev z g :=
  map_add (Polynomial.aeval z) _ _
@[simp] lemma ev_sub (z : A) (f g : ℂ[X]) : ev z (f-g) = ev z f - ev z g :=
  map_sub (Polynomial.aeval z) _ _
@[simp] lemma ev_mul (z : A) (f g : ℂ[X]) : ev z (f*g) = ev z f * ev z g :=
  map_mul (Polynomial.aeval z) _ _
@[simp] lemma ev_smul (z : A) (c : ℂ) (f : ℂ[X]) : ev z (c • f) = c • ev z f :=
  (Polynomial.aeval z : ℂ[X] →ₐ[ℂ] A).toLinearMap.map_smul c f

lemma der_mul (d : Derivation R A A) (p q : A) :
    d (p*q) = p * d q + q * d p := d.leibniz p q

noncomputable def df (f : ℂ[X]) : Derivation R A A :=
  ev xx f • dx + (ev zz f - ev xx f) • dy

lemma df_apply (f : ℂ[X]) (p : A) :
    df f p = ev xx f * dx p + (ev zz f - ev xx f) * dy p := rfl

@[simp] lemma df_xx (f : ℂ[X]) : df f xx = ev xx f := by simp [df_apply]
@[simp] lemma df_zz (f : ℂ[X]) : df f zz = ev zz f := by simp [df_apply]

@[simp] lemma dx_yi : dx yi = 0 := by simp [yi]
@[simp] lemma dy_yi : dy yi = -(yi^2) := by
  simp only [yi, dy_mon, pow_two, mon_mul, mul_one, Int.reduceNeg, Int.reduceSub,
    zero_add, Int.reduceAdd]
  apply eq_neg_of_add_eq_zero_left
  rw [← mon_add]
  simp

lemma df_yi (f : ℂ[X]) : df f yi = -(yi^2) * (ev zz f - ev xx f) := by
  rw [df_apply, dx_yi, dy_yi]
  ring

noncomputable def wb (f g : ℂ[X]) : ℂ[X] := f*g.derivative - g*f.derivative

lemma df_bracket (f g : ℂ[X]) (p : A) :
    df (wb f g) p = df f (df g p) - df g (df f p) := by
  rw [df_apply g p, df_apply f p]
  simp only [map_add, der_mul, map_sub, d_ev, df_xx, df_zz]
  simp only [df_apply, wb, ev_mul, ev_sub, dx_dy]
  ring

noncomputable def ep : R := TrivSqZeroExt.inr 1
noncomputable def beta : R := 1 + ep

noncomputable def pot (n : ℕ) (f : ℂ[X]) : A :=
  algebraMap R A (-(n : R) - beta) * (yi * (ev zz f - ev xx f)) +
  algebraMap R A beta * ev zz f.derivative

lemma pot_bracket (n : ℕ) (f g : ℂ[X]) :
    pot n (wb f g) = df f (pot n g) - df g (pot n f) := by
  simp only [pot, map_add, der_mul, Derivation.map_algebraMap, mul_zero, add_zero,
    map_sub, d_ev, df_xx, df_zz, df_yi, wb, ev_sub, ev_mul, derivative_mul,
    ev_add]
  ring

noncomputable def act (n : ℕ) (f : ℂ[X]) : Module.End ℂ A :=
  (df f).toLinearMap.restrictScalars ℂ + LinearMap.mulLeft ℂ (pot n f)

lemma act_apply (n : ℕ) (f : ℂ[X]) (p : A) :
    act n f p = df f p + pot n f * p := rfl

noncomputable instance : LieRing (Module.End ℂ A) := LieRing.ofAssociativeRing
noncomputable instance : LieAlgebra ℂ (Module.End ℂ A) := LieAlgebra.ofAssociativeAlgebra

noncomputable def rho (n : ℕ) : Witt →ₗ⁅ℂ⁆ Module.End ℂ A where
  toLinearMap :=
    { toFun := fun w => act n (w X)
      map_add' := by
        intro w v
        apply LinearMap.ext
        intro p
        change act n (w X + v X) p = act n (w X) p + act n (v X) p
        simp only [act_apply, df_apply, pot, ev_add, derivative_add]
        ring
      map_smul' := by
        intro c w
        apply LinearMap.ext
        intro p
        change act n (c • w X) p = c • act n (w X) p
        simp only [act_apply, df_apply, pot, derivative_smul, ev_smul]
        simp only [Algebra.smul_def]
        ring }
  map_lie' := by
    intro w v
    apply LinearMap.ext
    intro p
    change act n ((⁅w,v⁆ : Witt) X) p = (act n (w X) * act n (v X) -
      act n (v X) * act n (w X)) p
    rw [bracket_X]
    change act n (wb (w X) (v X)) p = _
    simp only [act_apply, Module.End.mul_apply, LinearMap.sub_apply, df_bracket,
      pot_bracket, map_add, der_mul]
    ring

noncomputable def rep (n : ℕ) : U →ₐ[ℂ] Module.End ℂ A :=
  UniversalEnvelopingAlgebra.lift ℂ (rho n)

lemma rep_ι (n : ℕ) (w : Witt) (p : A) :
    rep n ((UniversalEnvelopingAlgebra.ι ℂ) w) p = act n (w X) p := by
  change ((UniversalEnvelopingAlgebra.lift ℂ (rho n))
    ((UniversalEnvelopingAlgebra.ι ℂ) w)) p = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

lemma amon (r : R) : algebraMap R A r = mon 0 0 r := rfl

lemma scalar_mon (c : ℂ) : algebraMap ℂ A c = mon 0 0 (algebraMap ℂ R c) := by
  rw [IsScalarTower.algebraMap_eq ℂ R A]
  exact amon _

@[simp] lemma ev_X (z : A) : ev z Polynomial.X = z := Polynomial.aeval_X _
@[simp] lemma ev_one (z : A) : ev z 1 = 1 := map_one (Polynomial.aeval z)
@[simp] lemma ev_pow (z : A) (f : ℂ[X]) (k : ℕ) : ev z (f^k) = ev z f ^ k :=
  map_pow (Polynomial.aeval z) _ _

lemma ev_der_X_pow (z : A) (k : ℕ) :
    ev z (derivative (Polynomial.X ^ k)) = algebraMap R A (k : R) * z^(k-1) := by
  rw [derivative_X_pow, ev_mul, ev_pow, ev_X]
  simp [ev]

noncomputable def exponents (s : Set G) : Submodule R A :=
  Submodule.span R {p | ∃ a : G, ∃ r : R, a ∈ s ∧ p = mon a.1 a.2 r}

lemma exponents_mon {s : Set G} (a : G) (r : R) (h : a ∈ s) :
    mon a.1 a.2 r ∈ exponents s :=
  Submodule.subset_span ⟨a,r,h,rfl⟩

lemma linear_exponents {s : Set G} (L : A →ₗ[R] A) (N : Submodule R A)
    (h : ∀ a : G, ∀ r : R, a ∈ s → L (mon a.1 a.2 r) ∈ N)
    {p : A} (hp : p ∈ exponents s) : L p ∈ N := by
  apply ((Submodule.span_le (p := N.comap L)).mpr ?_) hp
  rintro _ ⟨a,r,ha,rfl⟩
  exact h a r ha

lemma exponents_mul {s t u : Set G} (h : ∀ a ∈ s, ∀ b ∈ t, a+b ∈ u) {p q : A}
    (hp : p ∈ exponents s) (hq : q ∈ exponents t) : p*q ∈ exponents u := by
  apply linear_exponents (LinearMap.mulRight R q) _ _ hp
  intro a r ha
  change mon a.1 a.2 r * q ∈ _
  apply linear_exponents (LinearMap.mulLeft R (mon a.1 a.2 r)) _ _ hq
  intro b v hb
  change mon a.1 a.2 r * mon b.1 b.2 v ∈ _
  rw [mon_mul]
  exact exponents_mon (a+b) (r*v) (h a ha b hb)

lemma exponents_pow {s : Set G} (h0 : 0 ∈ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, a+b ∈ s) {z : A}
    (hz : z ∈ exponents s) (k : ℕ) : z^k ∈ exponents s := by
  induction k with
  | zero => rw [pow_zero, ← mon_one]; exact exponents_mon 0 1 h0
  | succ k ih => rw [pow_succ]; exact exponents_mul h ih hz

lemma exponents_ev {s : Set G} (h0 : 0 ∈ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, a+b ∈ s) {z : A}
    (hz : z ∈ exponents s) (f : ℂ[X]) : ev z f ∈ exponents s := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [ev_add]; exact (exponents s).add_mem hf hg
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, ev_mul, ev_pow, ev_X]
    have hc : ev z (C c) = mon 0 0 (algebraMap ℂ R c) := by
      exact (Polynomial.aeval_C z c).trans (scalar_mon c)
    rw [hc]
    exact exponents_mul h (exponents_mon 0 _ h0) (exponents_pow h0 h hz k)

noncomputable abbrev reg : Submodule R A := exponents {a | 0 ≤ a.1}

lemma reg_mon (a b : ℤ) (r : R) (h : 0 ≤ a) : mon a b r ∈ reg :=
  exponents_mon (a,b) r h

lemma reg_add_exp (a : G) (ha : a ∈ ({a | 0 ≤ a.1} : Set G))
    (b : G) (hb : b ∈ ({a | 0 ≤ a.1} : Set G)) :
    a+b ∈ ({a | 0 ≤ a.1} : Set G) := by
  exact add_nonneg (show 0 ≤ a.1 from ha) (show 0 ≤ b.1 from hb)

lemma reg_mul {p q : A} (hp : p ∈ reg) (hq : q ∈ reg) : p*q ∈ reg :=
  exponents_mul reg_add_exp hp hq

lemma reg_pow {p : A} (hp : p ∈ reg) (k : ℕ) : p^k ∈ reg :=
  exponents_pow (le_refl (0 : ℤ)) reg_add_exp hp k

lemma xx_reg : xx ∈ reg := reg_mon _ _ _ (by decide)
lemma yy_reg : yy ∈ reg := reg_mon _ _ _ le_rfl
lemma zz_reg : zz ∈ reg := reg.add_mem xx_reg yy_reg
lemma yi_reg : yi ∈ reg := reg_mon _ _ _ le_rfl

lemma ev_reg {z : A} (hz : z ∈ reg) (f : ℂ[X]) : ev z f ∈ reg :=
  exponents_ev (le_refl (0 : ℤ)) reg_add_exp hz f

lemma dx_reg {p : A} (hp : p ∈ reg) : dx p ∈ reg := by
  apply linear_exponents dx.toLinearMap reg _ hp
  rintro ⟨a,b⟩ r (ha : 0 ≤ a)
  change dx (mon a b r) ∈ reg
  rw [dx_mon]
  by_cases h : a = 0
  · subst a
    simp
  · exact reg_mon _ _ _ (by omega)

lemma dy_reg {p : A} (hp : p ∈ reg) : dy p ∈ reg := by
  apply linear_exponents dy.toLinearMap reg _ hp
  rintro ⟨a,b⟩ r (ha : 0 ≤ a)
  change dy (mon a b r) ∈ reg
  rw [dy_mon]
  exact reg_mon _ _ _ ha

lemma pot_reg (n : ℕ) (f : ℂ[X]) : pot n f ∈ reg := by
  apply reg.add_mem
  · exact reg_mul (by rw [amon]; exact reg_mon _ _ _ le_rfl)
      (reg_mul yi_reg (reg.sub_mem (ev_reg zz_reg f) (ev_reg xx_reg f)))
  · exact reg_mul (by rw [amon]; exact reg_mon _ _ _ le_rfl) (ev_reg zz_reg _)

lemma act_reg (n : ℕ) (f : ℂ[X]) {p : A} (hp : p ∈ reg) : act n f p ∈ reg := by
  rw [act_apply, df_apply]
  exact reg.add_mem (reg.add_mem (reg_mul (ev_reg xx_reg _) (dx_reg hp))
    (reg_mul (reg.sub_mem (ev_reg zz_reg _) (ev_reg xx_reg _)) (dy_reg hp)))
    (reg_mul (pot_reg n f) hp)

lemma beta_ep : beta * ep = ep := by
  rw [beta, add_mul, one_mul, ep, TrivSqZeroExt.inr_mul_inr, add_zero]

lemma ep_fst : ep.fst = 0 := rfl
lemma ep_snd : ep.snd = 1 := rfl

-- The action preserves the regular terms and the infinitesimal terms
-- whose second exponent differs from the selected exponent.
noncomputable def good (n : ℕ) : Submodule R A :=
  reg ⊔ Submodule.span R {p | ∃ a b : ℤ, ∃ r : R, b ≠ (n : ℤ) ∧ p = mon a b (ep*r)}

lemma reg_good (n : ℕ) {p : A} (h : p ∈ reg) : p ∈ good n := (show reg ≤ good n from le_sup_left) h

lemma good_mon (n : ℕ) (a b : ℤ) (r : R) (h : b ≠ (n : ℤ)) :
    ep • mon a b r ∈ good n := by
  rw [mon_smul]
  apply (show _ ≤ good n from le_sup_right)
  exact Submodule.subset_span ⟨a,b,r,h,rfl⟩

lemma ev_x_horiz (f : ℂ[X]) : ev xx f ∈ exponents {a | a.2 = 0} := by
  apply exponents_ev (rfl : (0 : G).2 = 0) _ _ f
  · intro a ha b hb
    change a.2 + b.2 = 0
    rw [ha, hb, add_zero]
  · exact exponents_mon (1,0) 1 rfl

noncomputable def yshift (b : ℤ) : A := mon 0 b 1

lemma shift_cancel (b : ℤ) : yshift b * yshift (-b) = 1 := by
  simp [yshift, mon_mul]

lemma dy_shift (b : ℤ) :
    dy (yshift b) = algebraMap R A (b : R) * yi * yshift b := by
  rw [yshift, dy_mon, amon, yi, mon_mul, mon_mul]
  simp [sub_eq_add_neg, add_comm]

lemma act_eps (n : ℕ) (f : ℂ[X]) (p : A) :
    act n f (ep • p) = ep • (ev xx f * dx p +
      yshift ((n : ℤ)+1) * dy ((ev zz f - ev xx f) * (yshift (-(n : ℤ)-1) * p))) := by
  rw [show -(n : ℤ)-1 = -((n : ℤ)+1) by omega]
  let c : ℤ := (n : ℤ)+1
  have hb : algebraMap R A beta * algebraMap R A ep = algebraMap R A ep := by
    rw [← map_mul, beta_ep]
  have hc : -(↑((n : ℤ)+1) : R) = -(n : R)-1 := by
    push_cast
    ring
  have hhdy := dy_shift (-((n : ℤ)+1))
  rw [Int.cast_neg, hc, map_sub, map_neg, map_one] at hhdy
  rw [act_apply, df_apply, pot]
  simp only [Algebra.smul_def, der_mul, Derivation.map_algebraMap, mul_zero, add_zero,
    map_sub, d_ev, dy_xx, dy_zz, zero_mul, one_mul, sub_zero, hhdy, map_neg]
  calc
    _ = algebraMap R A ep * (ev xx f * dx p +
        ((ev zz f - ev xx f) * dy p + p * ev zz (derivative f) +
          (-algebraMap R A (n : R) - 1) * yi * (ev zz f - ev xx f) * p)) := by
      linear_combination (p * ev zz (derivative f) - yi * (ev zz f - ev xx f) * p) * hb
    _ = _ := by
      linear_combination
        -(algebraMap R A ep * ((ev zz f - ev xx f) * dy p +
          p * ev zz (derivative f) +
          (-algebraMap R A (n : R) - 1) * yi * (ev zz f - ev xx f) * p)) * (shift_cancel c)

lemma good_shift_derivative (n : ℕ) (p : A) :
    ep • (yshift ((n : ℤ)+1) * dy p) ∈ good n := by
  induction p using mon_ind with
  | h0 => simp
  | ha p q hp hq =>
    simp only [map_add, mul_add, smul_add]
    exact (good n).add_mem hp hq
  | hm a b r =>
    rw [dy_mon, yshift, mon_mul]
    simp only [zero_add, one_mul]
    by_cases h : b = 0
    · simp [h]
    · exact good_mon n a ((n : ℤ)+1+(b-1)) ((b : R)*r) (by omega)

lemma good_horizontal (n : ℕ) (a b : ℤ) (r : R) (hb : b ≠ (n : ℤ)) (f : ℂ[X]) :
    ep • (ev xx f * dx (mon a b r)) ∈ good n := by
  rw [dx_mon]
  let L : A →ₗ[R] A := ep • LinearMap.mulRight R (mon (a-1) b ((a : R)*r))
  apply linear_exponents L _ _ (ev_x_horiz f)
  rintro ⟨i,j⟩ v (hj : j = 0)
  subst j
  change ep • (mon i 0 v * mon (a-1) b ((a : R)*r)) ∈ _
  rw [mon_mul, zero_add]
  exact good_mon n _ _ _ hb

lemma act_good (n : ℕ) (f : ℂ[X]) {p : A} (hp : p ∈ good n) : act n f p ∈ good n := by
  let L : A →ₗ[R] A := (df f).toLinearMap + LinearMap.mulLeft R (pot n f)
  change p ∈ reg ⊔ _ at hp
  apply (sup_le (a := reg) (c := (good n).comap L) ?_ (Submodule.span_le.mpr ?_)) hp
  · intro p hp
    exact reg_good n (act_reg n f hp)
  · rintro _ ⟨a,b,r,h,rfl⟩
    change act n f (mon a b (ep*r)) ∈ good n
    rw [← mon_smul, act_eps, smul_add]
    exact (good n).add_mem (good_horizontal n a b r h f) (good_shift_derivative n _)

lemma coeff_mon (a b c d : ℤ) (r : R) :
    (mon a b r).coeff (c,d) = if (a,b) = (c,d) then r else 0 := by
  rw [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

def coefficient (a b : ℤ) : A →ₗ[R] R where
  toFun p := p.coeff (a,b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma good_coeff (n : ℕ) {a : ℤ} (ha : a < 0) {p : A} (hp : p ∈ good n) :
    p.coeff (a,n) = 0 := by
  let K := (coefficient a n).ker
  apply (sup_le (a := reg) (c := K) (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)) hp
  · rintro _ ⟨⟨c,d⟩,r,(hc : 0 ≤ c),rfl⟩
    change (mon c d r).coeff (a,n) = 0
    rw [coeff_mon, if_neg]
    intro h
    have he : c = a := congrArg Prod.fst h
    omega
  · rintro _ ⟨c,d,r,hd,rfl⟩
    change (mon c d (ep*r)).coeff (a,n) = 0
    rw [coeff_mon, if_neg]
    exact fun h => hd (congrArg Prod.snd h)

noncomputable def I (j : ℕ) : U :=
  UniversalEnvelopingAlgebra.ι ℂ (fieldOf (Polynomial.X ^ j))
noncomputable abbrev D : U := I 0
noncomputable abbrev H : U := I 1
noncomputable abbrev E (i : ℕ) : U := I (i+1)

lemma H_eq : H = UniversalEnvelopingAlgebra.ι ℂ e0 := by
  simp [I, fieldOf, e0]

lemma rep_I (n j : ℕ) (p : A) :
    rep n (I j) p = act n (Polynomial.X ^ j) p := by
  rw [I, rep_ι]
  simp

lemma rep_D (n : ℕ) (p : A) : rep n D p = dx p := by
  rw [rep_I]
  simp [act_apply, df_apply, pot, ev]

lemma rep_H (n : ℕ) (b : ℤ) (r : R) :
    rep n H (mon (-1) b r) = mon (-1) b (((b : R)-(n : R)-1)*r) := by
  have hy : ev zz Polynomial.X - ev xx Polynomial.X = yy := by simp [zz]
  have hc : algebraMap R A (-(n : R)-beta) + algebraMap R A beta = mon 0 0 (-(n : R)) :=
    ((map_add (algebraMap R A) _ _).symm).trans
      ((congrArg (algebraMap R A) (sub_add_cancel _ _)).trans (amon _))
  rw [rep_I, pow_one, act_apply, df_apply, pot, hy, ev_X, derivative_X, ev_one]
  simp only [yi_yy, mul_one]
  rw [hc, dx_mon, dy_mon, xx, yy]
  simp only [mon_mul, Int.reduceSub, Int.reduceAdd, zero_add, one_mul,
    Int.cast_neg, Int.cast_one, neg_one_mul, show (1 : ℤ)+(b-1) = b by omega]
  rw [← mon_add (-1) b, ← mon_add (-1) b]
  exact congrArg (mon (-1) b) (by ring)

lemma xx_pow (k : ℕ) : xx ^ k = mon k 0 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, xx, mon_mul]; simp

lemma yy_pow (k : ℕ) : yy ^ k = mon 0 k 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, yy, mon_mul]; simp

lemma zz_sub_yy_pow (k : ℕ) : ∃ q ∈ reg, zz^k - yy^k = xx*q := by
  induction k with
  | zero => exact ⟨0, reg.zero_mem, by simp⟩
  | succ k ih =>
    obtain ⟨q,hq,he⟩ := ih
    refine ⟨q*zz + yy^k, reg.add_mem (reg_mul hq zz_reg) (reg_pow yy_reg k), ?_⟩
    calc
      _ = (zz^k - yy^k) * zz + yy^k * (zz-yy) := by rw [pow_succ, pow_succ]; ring
      _ = _ := by rw [he, show zz-yy = xx by simp [zz]]; ring

noncomputable def fibre (n i : ℕ) (b : ℤ) : R := (b : R) - (n : R) + beta * (i : R)

lemma rep_E_mod (n i : ℕ) (hi : 0 < i) (b : ℤ) (r : R) :
    rep n (E i) (mon (-1) b r) - mon (-1) (b+i) (fibre n i b * r) ∈ reg := by
  obtain ⟨q,hq,hq'⟩ := zz_sub_yy_pow (i+1)
  obtain ⟨v,hv,hv'⟩ := zz_sub_yy_pow i
  have hq'' : zz^(i+1) - xx^(i+1) = yy^(i+1) + xx*(q-xx^i) := by
    rw [pow_succ xx]
    linear_combination hq'
  have hv'' : zz^i = yy^i + xx*v := by linear_combination hv'
  let p : A := mon (-1) b r
  let c : A := algebraMap R A ((b : R)-(n : R)-beta)
  let d : A := algebraMap R A (beta * ((i : R)+1))
  have hy : dy p = algebraMap R A (b : R) * yi * p := by
    dsimp only [p]
    rw [dy_mon, amon, yi, mon_mul, mon_mul]
    simp [sub_eq_add_neg, add_comm]
  have hlow : (c * yi * yy^(i+1) + d * yy^i) * p =
      mon (-1) (b+i) (fibre n i b*r) := by
    have hyy : yi * yy^(i+1) = yy^i := by
      rw [pow_succ', ← mul_assoc, yi_yy, one_mul]
    rw [mul_assoc c, hyy, ← add_mul]
    have hcd : c+d = algebraMap R A (fibre n i b) := by
      dsimp only [c,d,fibre]
      exact ((map_add (algebraMap R A) _ _).symm).trans
        (congrArg (algebraMap R A) (by ring))
    rw [hcd, amon, yy_pow]
    dsimp only [p]
    rw [mon_mul, mon_mul]
    simp [add_comm]
  change rep n (E i) p - _ ∈ reg
  have hex : rep n (E i) p - mon (-1) (b+i) (fibre n i b*r) =
      xx^(i+1) * dx p + (c * yi * (q-xx^i) + d*v) * (xx*p) := by
    rw [rep_I, act_apply, df_apply, pot, ev_pow, ev_X, ev_pow, ev_X, ev_der_X_pow,
      Nat.add_sub_cancel, hy, hq'', hv'', ← hlow]
    have hc : algebraMap R A (b : R) + algebraMap R A (-(n : R)-beta) = c :=
      ((map_add (algebraMap R A) _ _).symm).trans (congrArg (algebraMap R A) (by
        change (b : R) + (-(n : R)-beta) = (b : R)-(n : R)-beta
        ring))
    have hd : algebraMap R A beta * algebraMap R A ((i+1 : ℕ) : R) = d := by
      exact ((map_mul (algebraMap R A) _ _).symm).trans (congrArg (algebraMap R A) (by
        change beta * ((i+1 : ℕ) : R) = beta * ((i : R)+1)
        rw [Nat.cast_succ]))
    linear_combination
      ((yy^(i+1) + xx*(q-xx^i))*yi*p)*hc + ((yy^i+xx*v)*p)*hd
  rw [hex]
  apply reg.add_mem
  · dsimp only [p]
    rw [dx_mon, xx_pow, mon_mul]
    exact reg_mon _ _ _ (by omega)
  · apply reg_mul
    · exact reg.add_mem (reg_mul (reg_mul (by dsimp only [c]; rw [amon]; exact reg_mon _ _ _ le_rfl) yi_reg)
        (reg.sub_mem hq (reg_pow xx_reg _))) (reg_mul (by dsimp only [d]; rw [amon]; exact reg_mon _ _ _ le_rfl) hv)
    · dsimp only [p]
      rw [xx, mon_mul]
      exact reg_mon _ _ _ (by decide)

lemma rep_E_reg (n i : ℕ) {p : A} (hp : p ∈ reg) : rep n (E i) p ∈ reg := by
  rw [rep_I]
  exact act_reg _ _ hp

-- This combination cancels the scalar part of the action on the pole.
noncomputable def diff (i : ℕ) : U := E 1 * E (i-1) - E i * (H + (i : U))

noncomputable def test (i : ℕ) : U := D^i * diff i

lemma rep_map_nat (n i : ℕ) (p : A) : rep n (i : U) p = (i : R) • p := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    rw [map_add, LinearMap.add_apply, ih, add_smul, one_smul]
    simp

lemma diff_mod (n i : ℕ) (hi : 2 ≤ i) :
    rep n (diff i) (mon (-1) 0 1) - mon (-1) i (((i : R)-1)*ep) ∈ reg := by
  let p := mon (-1) 0 (1 : R)
  have h1 := rep_E_mod n (i-1) (by omega) 0 1
  have h2 := rep_E_reg n 1 h1
  rw [map_sub] at h2
  change rep n (E 1) (rep n (E (i-1)) p) -
    rep n (E 1) (mon (-1) (0+((i-1 : ℕ):ℤ)) (fibre n (i-1) 0 * 1)) ∈ reg at h2
  have h3 := rep_E_mod n 1 (by decide) (0+((i-1 : ℕ):ℤ)) (fibre n (i-1) 0 * 1)
  have h4 := reg.add_mem h2 h3
  rw [sub_add_sub_cancel] at h4
  have hb : (0 : ℤ) + (↑(i-1) : ℤ) + (↑(1 : ℕ) : ℤ) = i := by omega
  rw [hb] at h4
  have hh : rep n (H + (i : U)) p = mon (-1) 0 ((i : R) - (n : R) - 1) := by
    rw [map_add, LinearMap.add_apply, rep_H, rep_map_nat, mon_smul, ← mon_add]
    congr 1
    push_cast
    ring
  have h5 := rep_E_mod n i (by omega) 0 ((i : R) - (n : R) - 1)
  have hh5 := reg.sub_mem h4 h5
  rw [diff, map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, hh]
  have hcast : ((i-1 : ℕ) : R) = (i : R) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ i by omega), Nat.cast_one]
  have he : fibre n 1 (0 + (↑(i-1) : ℤ)) * (fibre n (i-1) 0 * 1) -
      fibre n i 0 * ((i : R) - (n : R) - 1) = ((i : R)-1)*ep := by
    simp only [fibre, zero_add, Int.cast_natCast, Int.cast_zero, Nat.cast_one, hcast]
    have hb' : beta*beta-beta = ep := by
      calc
        beta*beta-beta = beta*ep := by rw [show beta = 1+ep from rfl] <;> ring
        _ = ep := beta_ep
    linear_combination ((i : R)-1)*hb'
  have hm : mon (-1) i (fibre n 1 (0 + (↑(i-1) : ℤ)) * (fibre n (i-1) 0 * 1)) -
      mon (-1) i (fibre n i 0 * ((i : R) - (n : R) - 1)) =
      mon (-1) i (((i : R)-1)*ep) := by
    change AddMonoidAlgebra.single _ _ - AddMonoidAlgebra.single _ _ = _
    rw [sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
    change mon (-1) i _ + mon (-1) i _ = _
    rw [← mon_add, ← sub_eq_add_neg, he]
  rw [← hm]
  simp only [zero_add] at hh5 ⊢
  convert hh5 using 1 <;> abel

noncomputable instance : LieRing U := LieRing.ofAssociativeRing
noncomputable instance : LieAlgebra ℂ U := LieAlgebra.ofAssociativeAlgebra

lemma rep_preserves (n : ℕ) (N : Submodule R A)
    (h : ∀ f p, p ∈ N → act n f p ∈ N) (u : U) {p : A} (hp : p ∈ N) :
    rep n u p ∈ N := by
  let S : Subalgebra ℂ U :=
    { carrier := {u | ∀ q ∈ N, rep n u q ∈ N}
      add_mem' := by
        intro u v hu hv q hq
        rw [map_add, LinearMap.add_apply]
        exact N.add_mem (hu q hq) (hv q hq)
      mul_mem' := by
        intro u v hu hv q hq
        rw [map_mul, Module.End.mul_apply]
        exact hu _ (hv q hq)
      algebraMap_mem' := by
        intro c q hq
        rw [AlgHom.commutes]
        exact (N.restrictScalars ℂ).smul_mem c hq }
  letI : LieRing S := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ S := LieAlgebra.ofAssociativeAlgebra
  let incl : Witt →ₗ⁅ℂ⁆ S :=
    { toLinearMap := (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap.codRestrict S.toSubmodule
        (by
          intro w q hq
          change rep n ((UniversalEnvelopingAlgebra.ι ℂ) w) q ∈ N
          rw [rep_ι]
          exact h _ _ hq)
      map_lie' := by
        intro x y
        apply Subtype.ext
        exact LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ) x y }
  let liftS : U →ₐ[ℂ] S := UniversalEnvelopingAlgebra.lift ℂ incl
  have he : S.val.comp liftS = AlgHom.id ℂ U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro w
    change S.val (liftS ((UniversalEnvelopingAlgebra.ι ℂ) w)) = _
    dsimp only [liftS]
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hu : u ∈ S := by
    have := (liftS u).property
    rwa [show (liftS u : U) = u from DFunLike.congr_fun he u] at this
  exact hu p hp

noncomputable def scale (k : ℕ) : R := (-1)^k * (k.factorial : R)

lemma rep_D_pow (n k : ℕ) (b : ℤ) (r : R) :
    rep n (D^k) (mon (-1) b r) = mon (-1-(k : ℤ)) b (scale k*r) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, rep_D, dx_mon]
    rw [show -1-(↑k : ℤ)-1 = -1-(↑(k+1) : ℤ) by omega]
    congr 1
    simp only [scale, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    push_cast
    ring

lemma test_mod (n i : ℕ) (hi : 2 ≤ i) :
    rep n (test i) (mon (-1) 0 1) -
      mon (-1-(i : ℤ)) i (scale i * (((i : R)-1)*ep)) ∈ reg := by
  have h := rep_preserves n reg (fun f _ hp => act_reg n f hp) (D^i) (diff_mod n i hi)
  rw [LinearMap.map_sub, rep_D_pow] at h
  rw [test, map_mul, Module.End.mul_apply]
  exact h

lemma eigen_mul {x y : U} {c d : ℂ}
    (hx : H*x - x*H = c • x) (hy : H*y - y*H = d • y) :
    H*(x*y) - (x*y)*H = (c+d) • (x*y) := by
  calc
    _ = (H*x-x*H)*y + x*(H*y-y*H) := by noncomm_ring
    _ = _ := by rw [hx, hy, smul_mul_assoc, mul_smul_comm, add_smul]

lemma eigen_sub {x y : U} {c : ℂ}
    (hx : H*x - x*H = c • x) (hy : H*y - y*H = c • y) :
    H*(x-y) - (x-y)*H = c • (x-y) := by
  rw [mul_sub, sub_mul, smul_sub, ← hx, ← hy]
  abel

lemma eigen_I (j : ℕ) : H*(I j) - (I j)*H = ((j : ℂ)-1) • I j := by
  have hw : ⁅e0,fieldOf (Polynomial.X ^ j)⁆ = ((j : ℂ)-1) • fieldOf (Polynomial.X ^ j) := by
    apply Polynomial.derivation_ext
    rw [bracket_X]
    have h0 : e0 Polynomial.X = Polynomial.X := by simp [e0]
    change _ = ((j : ℂ)-1) • (fieldOf (Polynomial.X ^ j) Polynomial.X)
    simp only [h0, fieldOf_apply, derivative_X, mul_one]
    rw [derivative_X_pow]
    cases j with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel]
      have hself (z : ℂ) : algebraMap ℂ ℂ z = z := rfl
      simp only [Algebra.smul_def, Polynomial.algebraMap_apply, map_sub, map_one, pow_succ, hself]
      ring
  have h := congrArg (UniversalEnvelopingAlgebra.ι ℂ) hw
  change _ = _ at h
  rw [LieHom.map_lie, map_smul] at h
  change (UniversalEnvelopingAlgebra.ι ℂ e0) * I j -
    I j * (UniversalEnvelopingAlgebra.ι ℂ e0) = _ at h
  rwa [← H_eq] at h

lemma eigen_D_pow (i : ℕ) : H*D^i - D^i*H = (-(i : ℂ)) • D^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hd : H*D-D*H = (-1 : ℂ) • D := by simpa using eigen_I 0
    rw [pow_succ]
    convert eigen_mul ih hd using 1
    push_cast
    ring

lemma eigen_E (i : ℕ) : H*(E i) - (E i)*H = (i : ℂ) • E i := by
  simpa using eigen_I (i+1)

lemma test_mem (i : ℕ) (hi : 2 ≤ i) : test i ∈ degZero := by
  have hhi : H*(H+(i : U)) - (H+(i : U))*H = (0 : ℂ) • (H+(i : U)) := by
    rw [zero_smul, mul_add, add_mul, (Nat.cast_commute i H).eq]
    abel
  have hh1 := eigen_mul (eigen_E 1) (eigen_E (i-1))
  have hh2 := eigen_mul (eigen_E i) hhi
  have hc : (↑(1 : ℕ) : ℂ) + (↑(i-1 : ℕ) : ℂ) = i := by
    rw [← Nat.cast_add, show 1+(i-1) = i by omega]
  rw [hc] at hh1
  rw [add_zero] at hh2
  have h := eigen_mul (eigen_D_pow i) (eigen_sub hh1 hh2)
  change H*test i - test i*H = (-(i : ℂ) + (i : ℂ)) • test i at h
  rw [neg_add_cancel, zero_smul] at h
  apply (Subalgebra.mem_centralizer_iff ℂ).2
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  rw [hg, ← H_eq]
  exact sub_eq_zero.mp h

noncomputable def gen (k : ℕ) : degZero := ⟨test (k+2), test_mem (k+2) (by omega)⟩

lemma test_good (n i : ℕ) (hi : 2 ≤ i) (hne : i ≠ n) :
    rep n (test i) (mon (-1) 0 1) ∈ good n := by
  have h := reg_good n (test_mod n i hi)
  have he : scale i * (((i : R)-1)*ep) = ep * (scale i * ((i : R)-1)) := by ring
  have h' := good_mon n (-1-(i : ℤ)) i (scale i * ((i : R)-1)) (by exact_mod_cast hne)
  rw [mon_smul, ← he] at h'
  simpa only [sub_add_cancel] using (good n).add_mem h h'

lemma test_not_good (n : ℕ) (hn : 2 ≤ n) :
    rep n (test n) (mon (-1) 0 1) ∉ good n := by
  intro h
  have hh := (good n).sub_mem h (reg_good n (test_mod n n hn))
  rw [sub_sub_cancel] at hh
  have hz := good_coeff n (by omega : -1-(n : ℤ) < 0) hh
  rw [coeff_mon, if_pos rfl] at hz
  have hs := congrArg TrivSqZeroExt.snd hz
  simp [scale, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, ep_fst, ep_snd] at hs
  have hn' : (n : ℂ) - 1 ≠ 0 := by
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hnR))
  exact hn' (hs.resolve_left (Nat.factorial_ne_zero n))

noncomputable def detectingIdeal (n : ℕ) : Submodule degZero degZero where
  carrier := {u | rep n u.val (mon (-1) 0 1) ∈ good n}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change rep n (a.val+b.val) (mon (-1) 0 1) ∈ good n
    rw [map_add, LinearMap.add_apply]
    exact (good n).add_mem ha hb
  smul_mem' := by
    intro a b hb
    change rep n (a.val*b.val) (mon (-1) 0 1) ∈ good n
    rw [map_mul, Module.End.mul_apply]
    exact rep_preserves n (good n) (fun f _ hp => act_good n f hp) a.val hb

noncomputable def chain : ℕ →o Submodule degZero degZero where
  toFun k := Submodule.span degZero {x | ∃ j < k, x = gen j}
  monotone' := by
    intro a b hab
    apply Submodule.span_mono
    rintro x ⟨i,hi,rfl⟩
    exact ⟨i, lt_of_lt_of_le hi hab, rfl⟩

lemma gen_not_mem (k : ℕ) : gen k ∉ chain k := by
  have h : chain k ≤ detectingIdeal (k+2) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact test_good (k+2) (j+2) (by omega) (by omega)
  exact fun hk => test_not_good (k+2) (by omega) (h hk)

end OMA.WittZero

theorem OMA.disproof : ¬ (@OMA.S_arxiv_2510_00756.claim) := by
  intro h
  obtain ⟨k,hk⟩ := monotone_stabilizes_iff_noetherian.mpr h.1 OMA.WittZero.chain
  apply OMA.WittZero.gen_not_mem k
  rw [hk (k+1) (by omega)]
  exact Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩
