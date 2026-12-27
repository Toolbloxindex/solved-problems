module

public import FeliuHelmer.CrntCore

/-!
# FluxReduction: Feliu-Helmer Flux Bijection and Interval Localization

For a fully open mass-action network with one reversible reaction
`∑ a_i X_i <-> ∑ b_i X_i` (rate constants `k_pos, k_neg > 0`) and inflows/outflows
`0 <-> X_i` (rate constants `p_i, q_i > 0`):

- If `a = b` (stoichiometric vector `d = 0`), the unique positive steady state is `x_i = p_i / q_i`.
- Otherwise, positive steady states correspond bijectively to roots `t ∈ I` of the scalar
  flux equation `t = A(t) * (1 - w(t))`, where `I = {t | ∀ i, r_i + s_i * t > 0}` is a convex
  interval containing `0`.
- The ratio `w(t) = (k_neg / k_pos) * ∏ i, (r_i + s_i * t)^(b_i - a_i)` is strictly increasing
  on `I`, with `w'(t) / w(t) = ∑ i, d_i^2 / (q_i * x_i(t)) > 0`.
- If `w(0) = 1`, then `t = 0` is the unique root in `I`.
- If `w(0) > 1`, swapping `(a, k_pos)` with `(b, k_neg)` preserves the steady-state set and
  inverts `w(0)` into `(0, 1)`.
- If `w(0) < 1`, every root in `I` lies in the convex interval `J = {t ∈ I | 0 < t ∧ w(t) < 1}`.
-/

@[expose] public section

namespace FeliuHelmer

/-- Bundled positive parameters for a fully open single-reversible-reaction network. -/
structure OpenReactionData (n : ℕ) where
  a : Fin n → ℕ
  b : Fin n → ℕ
  k_pos : ℝ
  k_neg : ℝ
  p : Fin n → ℝ
  q : Fin n → ℝ
  hk_pos : 0 < k_pos
  hk_neg : 0 < k_neg
  hp : ∀ i, 0 < p i
  hq : ∀ i, 0 < q i

namespace OpenReactionData

noncomputable section

variable {n : ℕ} (D : OpenReactionData n)

/-- Net stoichiometric change `d_i = b_i - a_i ∈ ℤ`. -/
def stoich (i : Fin n) : ℤ := (D.b i : ℤ) - (D.a i : ℤ)

/-- Flow equilibrium concentration `r_i = p_i / q_i`. -/
def r (i : Fin n) : ℝ := D.p i / D.q i

/-- Flux slope `s_i = (b_i - a_i) / q_i`. -/
def s (i : Fin n) : ℝ := ((D.b i : ℝ) - (D.a i : ℝ)) / D.q i

/-- Affine concentration curve `x_i(t) = r_i + s_i * t`. -/
def xLine (t : ℝ) (i : Fin n) : ℝ := D.r i + D.s i * t

/-- Net reaction flux `k_+ x^a - k_- x^b`. -/
def flux (x : Fin n → ℝ) : ℝ :=
  D.k_pos * monomial x D.a - D.k_neg * monomial x D.b

/-- Positive flux domain `I = {t ∈ ℝ | ∀ i, x_i(t) > 0}`. -/
def I : Set ℝ := {t : ℝ | ∀ i, 0 < D.xLine t i}

/-- Forward reaction rate along the flux line: `A(t) = k_+ x(t)^a`. -/
def A (t : ℝ) : ℝ := D.k_pos * monomial (D.xLine t) D.a

/-- Reverse reaction rate along the flux line: `B(t) = k_- x(t)^b`. -/
def B (t : ℝ) : ℝ := D.k_neg * monomial (D.xLine t) D.b

/-- Reverse-to-forward rate ratio `w(t) = (k_- / k_+) ∏_i x_i(t)^(b_i - a_i)`. -/
def w (t : ℝ) : ℝ :=
  (D.k_neg / D.k_pos) * ∏ i, (D.xLine t i) ^ (D.stoich i)

/-- Explicit derivative `w'(t) = w(t) ∑_i d_i^2 / (q_i x_i(t))`. -/
def wDeriv (t : ℝ) : ℝ :=
  D.w t * ∑ i, ((D.b i : ℝ) - (D.a i : ℝ)) ^ 2 / (D.q i * D.xLine t i)

/-- Set of solutions `t ∈ I` to the Feliu-Helmer flux equation `t = A(t) (1 - w(t))`. -/
def fluxRoots : Set ℝ := {t ∈ D.I | t = D.A t * (1 - D.w t)}

/-- Localized positive root interval `J = {t ∈ I | 0 < t ∧ w(t) < 1}`. -/
def J : Set ℝ := {t ∈ D.I | 0 < t ∧ D.w t < 1}

/-- Orientation-swapped network exchanging `(a, k_pos)` and `(b, k_neg)`. -/
def swap : OpenReactionData n where
  a := D.b
  b := D.a
  k_pos := D.k_neg
  k_neg := D.k_pos
  p := D.p
  q := D.q
  hk_pos := D.hk_neg
  hk_neg := D.hk_pos
  hp := D.hp
  hq := D.hq

lemma r_pos (i : Fin n) : 0 < D.r i := div_pos (D.hp i) (D.hq i)

lemma stoich_cast (i : Fin n) : (D.stoich i : ℝ) = (D.b i : ℝ) - (D.a i : ℝ) := by
  simp [stoich]

lemma stoich_mul_s_nonneg (i : Fin n) : 0 ≤ (D.stoich i : ℝ) * D.s i := by
  rw [D.stoich_cast, s]
  have hq := D.hq i
  have hsq : 0 ≤ ((D.b i : ℝ) - (D.a i : ℝ)) ^ 2 := sq_nonneg _
  have heq : ((D.b i : ℝ) - (D.a i : ℝ)) * (((D.b i : ℝ) - (D.a i : ℝ)) / D.q i) =
      ((D.b i : ℝ) - (D.a i : ℝ)) ^ 2 / D.q i := by ring
  rw [heq]
  exact div_nonneg hsq hq.le

/-- Case `d = 0`: when `a = b`, the unique positive steady state is `x_i = p_i / q_i`. -/
lemma steadyStates_eq_singleton_of_stoich_zero (hab : ∀ i, D.a i = D.b i) :
    posSteadyStates D.a D.b D.k_pos D.k_neg D.p D.q = {D.r} := by
  ext x
  simp only [posSteadyStates, Set.mem_ofPred_eq, IsPosSteadyState, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, heq⟩
    funext i
    have hi := heq i
    have hq_ne : D.q i ≠ 0 := (D.hq i).ne'
    rw [hab i, sub_self, zero_mul, zero_add] at hi
    rw [r, eq_div_iff hq_ne]
    linarith
  · rintro rfl
    refine ⟨D.r_pos, fun i => ?_⟩
    have hq_ne : D.q i ≠ 0 := (D.hq i).ne'
    rw [hab i, sub_self, zero_mul, zero_add, r, mul_div_cancel₀ _ hq_ne, sub_self]

lemma zero_mem_I : (0 : ℝ) ∈ D.I := by
  intro i
  simpa [xLine] using D.r_pos i

lemma convex_I : Convex ℝ D.I := by
  intro t₁ ht₁ t₂ ht₂ u v hu hv huv i
  have h1 : 0 < D.xLine t₁ i := ht₁ i
  have h2 : 0 < D.xLine t₂ i := ht₂ i
  have hlin : D.xLine (u • t₁ + v • t₂) i = u * D.xLine t₁ i + v * D.xLine t₂ i := by
    simp only [xLine, smul_eq_mul]
    calc D.r i + D.s i * (u * t₁ + v * t₂)
        = (u + v) * D.r i + D.s i * (u * t₁ + v * t₂) := by rw [huv, one_mul]
      _ = u * (D.r i + D.s i * t₁) + v * (D.r i + D.s i * t₂) := by ring
  rw [hlin]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have hv1 : v = 1 := by linarith
    subst hv1
    simpa using h2
  · have hterm1 : 0 < u * D.xLine t₁ i := mul_pos hu' h1
    have hterm2 : 0 ≤ v * D.xLine t₂ i := mul_nonneg hv h2.le
    linarith

lemma A_pos {t : ℝ} (ht : t ∈ D.I) : 0 < D.A t :=
  mul_pos D.hk_pos (monomial_pos ht D.a)

lemma B_pos {t : ℝ} (ht : t ∈ D.I) : 0 < D.B t :=
  mul_pos D.hk_neg (monomial_pos ht D.b)

lemma w_pos {t : ℝ} (ht : t ∈ D.I) : 0 < D.w t := by
  unfold w
  apply mul_pos (div_pos D.hk_neg D.hk_pos)
  exact Finset.prod_pos fun i _ => zpow_pos (ht i) (D.stoich i)

lemma A_mul_w_eq_B {t : ℝ} (ht : t ∈ D.I) : D.A t * D.w t = D.B t := by
  unfold A B w monomial
  have hk_ne : D.k_pos ≠ 0 := D.hk_pos.ne'
  calc D.k_pos * (∏ i, D.xLine t i ^ D.a i) *
        ((D.k_neg / D.k_pos) * ∏ i, D.xLine t i ^ D.stoich i)
      = (D.k_pos * (D.k_neg / D.k_pos)) *
        ((∏ i, D.xLine t i ^ D.a i) * ∏ i, D.xLine t i ^ D.stoich i) := by ring
    _ = D.k_neg * ∏ i, (D.xLine t i ^ D.a i * D.xLine t i ^ D.stoich i) := by
        rw [mul_div_cancel₀ _ hk_ne, Finset.prod_mul_distrib]
    _ = D.k_neg * ∏ i, D.xLine t i ^ D.b i := by
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hne : D.xLine t i ≠ 0 := (ht i).ne'
        rw [← zpow_natCast (D.xLine t i) (D.a i), ← zpow_add₀ hne]
        have hexp : (D.a i : ℤ) + D.stoich i = (D.b i : ℤ) := by
          simp [stoich]
        rw [hexp, zpow_natCast]

lemma A_mul_one_sub_w {t : ℝ} (ht : t ∈ D.I) :
    D.A t * (1 - D.w t) = D.flux (D.xLine t) := by
  unfold flux
  calc D.A t * (1 - D.w t) = D.A t - D.A t * D.w t := by ring
    _ = D.A t - D.B t := by rw [D.A_mul_w_eq_B ht]
    _ = D.k_pos * monomial (D.xLine t) D.a - D.k_neg * monomial (D.xLine t) D.b := rfl

lemma xLine_injective_of_ne (hne : ∃ i, D.a i ≠ D.b i) :
    Function.Injective D.xLine := by
  rcases hne with ⟨i₀, hi₀⟩
  intro t₁ t₂ h
  have hi := congrFun h i₀
  simp only [xLine] at hi
  have hs_ne : D.s i₀ ≠ 0 := by
    unfold s
    apply div_ne_zero
    · intro hsub
      apply hi₀
      have : (D.b i₀ : ℝ) = (D.a i₀ : ℝ) := sub_eq_zero.mp hsub
      exact (Nat.cast_injective this).symm
    · exact (D.hq i₀).ne'
  have hmul : D.s i₀ * t₁ = D.s i₀ * t₂ := by linarith
  exact mul_left_cancel₀ hs_ne hmul

/-- Exact bijection between scalar flux roots `t ∈ D.fluxRoots` and positive mass-action
steady states whenever `a ≠ b`. -/
theorem flux_bijOn (hne : ∃ i, D.a i ≠ D.b i) :
    Set.BijOn D.xLine D.fluxRoots (posSteadyStates D.a D.b D.k_pos D.k_neg D.p D.q) := by
  refine ⟨?_, (D.xLine_injective_of_ne hne).injOn, ?_⟩
  · rintro t ⟨htI, htEq⟩
    refine ⟨htI, fun i => ?_⟩
    have hflux : D.flux (D.xLine t) = t := by
      rw [← D.A_mul_one_sub_w htI, ← htEq]
    have hq_ne : D.q i ≠ 0 := (D.hq i).ne'
    change ((D.b i : ℝ) - (D.a i : ℝ)) * D.flux (D.xLine t) + D.p i - D.q i * D.xLine t i = 0
    rw [hflux]
    simp only [xLine, r, s]
    field_simp [hq_ne]
    ring
  · rintro x ⟨hxpos, hxeq⟩
    refine ⟨D.flux x, ?_, ?_⟩
    · have hx_eq_line : x = D.xLine (D.flux x) := by
        funext i
        have hi := hxeq i
        have hq_ne : D.q i ≠ 0 := (D.hq i).ne'
        simp only [xLine, r, s, flux]
        field_simp [hq_ne]
        linarith
      have hflux_mem : D.flux x ∈ D.I := by
        intro i
        rw [← hx_eq_line]
        exact hxpos i
      refine ⟨hflux_mem, ?_⟩
      rw [D.A_mul_one_sub_w hflux_mem, ← hx_eq_line]
    · funext i
      have hi := hxeq i
      have hq_ne : D.q i ≠ 0 := (D.hq i).ne'
      simp only [xLine, r, s, flux]
      field_simp [hq_ne]
      linarith

/-- Derivative formula `w'(t) = w(t) * ∑ i, d_i^2 / (q_i * x_i(t))` on `I`. -/
lemma hasDerivAt_w {t : ℝ} (ht : t ∈ D.I) :
    HasDerivAt D.w (D.wDeriv t) t := by
  have hd_fac : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun x => (D.xLine x i) ^ (D.stoich i))
        ((D.stoich i : ℝ) * (D.xLine t i) ^ (D.stoich i - 1) * D.s i) t := by
    intro i _
    have hne : D.xLine t i ≠ 0 := (ht i).ne'
    exact hasDerivAt_affine_zpow (D.stoich i) hne
  have hne_fac : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (D.xLine t i) ^ (D.stoich i) ≠ 0 := by
    intro i _
    exact (zpow_pos (ht i) (D.stoich i)).ne'
  have hprod := (hasDerivAt_finset_prod_logDeriv Finset.univ hd_fac hne_fac).const_mul
    (D.k_neg / D.k_pos)
  refine hprod.congr_deriv ?_
  unfold wDeriv w
  rw [mul_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx_ne : D.xLine t i ≠ 0 := (ht i).ne'
  have hq_ne : D.q i ≠ 0 := (D.hq i).ne'
  have hzp_ne : (D.xLine t i) ^ (D.stoich i) ≠ 0 := (zpow_pos (ht i) (D.stoich i)).ne'
  have hzp_eq : (D.xLine t i) ^ (D.stoich i - 1) =
      (D.xLine t i) ^ (D.stoich i) / D.xLine t i := by
    rw [zpow_sub₀ hx_ne, zpow_one]
  rw [hzp_eq, D.stoich_cast, s]
  field_simp [hx_ne, hq_ne, hzp_ne]

lemma wDeriv_pos (hne : ∃ i, D.a i ≠ D.b i) {t : ℝ} (ht : t ∈ D.I) :
    0 < D.wDeriv t := by
  rcases hne with ⟨i₀, hi₀⟩
  unfold wDeriv
  apply mul_pos (D.w_pos ht)
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ ((D.b i : ℝ) - (D.a i : ℝ)) ^ 2 / (D.q i * D.xLine t i) := by
    intro i _
    exact div_nonneg (sq_nonneg _) (mul_pos (D.hq i) (ht i)).le
  have hpos_i0 : 0 < ((D.b i₀ : ℝ) - (D.a i₀ : ℝ)) ^ 2 / (D.q i₀ * D.xLine t i₀) := by
    apply div_pos
    · apply sq_pos_of_ne_zero
      intro hsub
      apply hi₀
      have : (D.b i₀ : ℝ) = (D.a i₀ : ℝ) := sub_eq_zero.mp hsub
      exact (Nat.cast_injective this).symm
    · exact mul_pos (D.hq i₀) (ht i₀)
  exact Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀, hpos_i0⟩

/-- `w` is strictly increasing on `I` whenever `a ≠ b`. -/
lemma strictMonoOn_w (hne : ∃ i, D.a i ≠ D.b i) :
    StrictMonoOn D.w D.I := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsub : Set.Icc t₁ t₂ ⊆ D.I := D.convex_I.ordConnected.out ht₁ ht₂
  have hcont : ContinuousOn D.w (Set.Icc t₁ t₂) :=
    fun x hx => (D.hasDerivAt_w (hsub hx)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo t₁ t₂, HasDerivAt D.w (D.wDeriv x) x :=
    fun x hx => D.hasDerivAt_w (hsub (Set.Ioo_subset_Icc_self hx))
  obtain ⟨c, hcIoo, hcSlope⟩ := exists_hasDerivAt_eq_slope D.w D.wDeriv hlt hcont hderiv
  have hc_pos : 0 < D.wDeriv c := D.wDeriv_pos hne (hsub (Set.Ioo_subset_Icc_self hcIoo))
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr hlt
  have hnum : 0 < D.w t₂ - D.w t₁ := by
    rw [hcSlope] at hc_pos
    exact (div_pos_iff_of_pos_right hdt).mp hc_pos
  linarith

/-- Case `w(0) = 1`: `t = 0` is the unique root of the flux equation in `I`. -/
lemma fluxRoots_eq_singleton_zero_of_w_zero_eq_one (hne : ∃ i, D.a i ≠ D.b i)
    (hw0 : D.w 0 = 1) :
    D.fluxRoots = {0} := by
  ext t
  simp only [fluxRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨htI, htEq⟩
    have hmono := D.strictMonoOn_w hne
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hwt : D.w t < 1 := hw0 ▸ hmono htI D.zero_mem_I hlt
      have hpos : 0 < D.A t * (1 - D.w t) := mul_pos (D.A_pos htI) (sub_pos.mpr hwt)
      linarith
    · rfl
    · have hwt : 1 < D.w t := hw0 ▸ hmono D.zero_mem_I htI hgt
      have hneg : D.A t * (1 - D.w t) < 0 :=
        mul_neg_of_pos_of_neg (D.A_pos htI) (sub_neg.mpr hwt)
      linarith
  · rintro rfl
    refine ⟨D.zero_mem_I, ?_⟩
    rw [hw0, sub_self, mul_zero]

/-- Swapping `(a, k_pos)` and `(b, k_neg)` inverts `w(0)`. -/
lemma w_zero_mul_swap_w_zero : D.w 0 * D.swap.w 0 = 1 := by
  simp only [w, swap, xLine, r, stoich, mul_zero, add_zero]
  have hk1 : D.k_pos ≠ 0 := D.hk_pos.ne'
  have hk2 : D.k_neg ≠ 0 := D.hk_neg.ne'
  calc (D.k_neg / D.k_pos) * (∏ i, (D.p i / D.q i) ^ ((D.b i : ℤ) - (D.a i : ℤ))) *
        ((D.k_pos / D.k_neg) * ∏ i, (D.p i / D.q i) ^ ((D.a i : ℤ) - (D.b i : ℤ)))
      = ((D.k_neg / D.k_pos) * (D.k_pos / D.k_neg)) *
        ∏ i, ((D.p i / D.q i) ^ ((D.b i : ℤ) - (D.a i : ℤ)) *
          (D.p i / D.q i) ^ ((D.a i : ℤ) - (D.b i : ℤ))) := by
        rw [Finset.prod_mul_distrib]
        ring
    _ = 1 * ∏ i, (1 : ℝ) := by
        congr 1
        · field_simp [hk1, hk2]
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hne : D.p i / D.q i ≠ 0 := (D.r_pos i).ne'
          rw [← zpow_add₀ hne]
          have hexp : ((D.b i : ℤ) - (D.a i : ℤ)) + ((D.a i : ℤ) - (D.b i : ℤ)) = 0 := by ring
          rw [hexp, zpow_zero]
    _ = 1 := by simp

lemma swap_w_zero_lt_one (hw0 : 1 < D.w 0) : D.swap.w 0 < 1 := by
  have hmul := D.w_zero_mul_swap_w_zero
  have hpos : 0 < D.swap.w 0 := D.swap.w_pos D.swap.zero_mem_I
  nlinarith

/-- Case `w(0) < 1`: all roots of `t = A(t)(1 - w(t))` in `I` lie in `J = I ∩ {t > 0, w(t) < 1}`. -/
lemma fluxRoots_eq_J_roots_of_w_zero_lt_one (hne : ∃ i, D.a i ≠ D.b i) (hw0 : D.w 0 < 1) :
    D.fluxRoots = {t ∈ D.J | t = D.A t * (1 - D.w t)} := by
  ext t
  simp only [fluxRoots, J, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨htI, htEq⟩
    have hmono := D.strictMonoOn_w hne
    have ht_pos : 0 < t := by
      by_contra hle
      have hle' : t ≤ 0 := not_lt.mp hle
      have hwt : D.w t ≤ D.w 0 := hmono.monotoneOn htI D.zero_mem_I hle'
      have h1mw : 0 < 1 - D.w t := by linarith
      have hpos : 0 < D.A t * (1 - D.w t) := mul_pos (D.A_pos htI) h1mw
      linarith
    have hwt_lt : D.w t < 1 := by
      by_contra hge
      have hge' : 1 ≤ D.w t := not_lt.mp hge
      have h1mw : 1 - D.w t ≤ 0 := by linarith
      have hnonpos : D.A t * (1 - D.w t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (D.A_pos htI).le h1mw
      linarith
    exact ⟨⟨htI, ht_pos, hwt_lt⟩, htEq⟩
  · rintro ⟨⟨htI, _, _⟩, htEq⟩
    exact ⟨htI, htEq⟩

/-- `J = {t ∈ I | 0 < t ∧ w(t) < 1}` is convex whenever `a ≠ b`. -/
lemma convex_J (hne : ∃ i, D.a i ≠ D.b i) : Convex ℝ D.J := by
  intro t₁ ht₁ t₂ ht₂ u v hu hv huv
  have hmono := (D.strictMonoOn_w hne).monotoneOn
  have hI : u • t₁ + v • t₂ ∈ D.I := D.convex_I ht₁.1 ht₂.1 hu hv huv
  have hpos : 0 < u • t₁ + v • t₂ := by
    simp only [smul_eq_mul]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1
      simpa using ht₂.2.1
    · nlinarith [ht₁.2.1, ht₂.2.1]
  have hw_lt : D.w (u • t₁ + v • t₂) < 1 := by
    simp only [smul_eq_mul]
    rcases le_total t₁ t₂ with hle | hle
    · have hcomb : u * t₁ + v * t₂ ≤ t₂ := by
        calc u * t₁ + v * t₂ ≤ u * t₂ + v * t₂ := by gcongr
          _ = (u + v) * t₂ := by ring
          _ = t₂ := by rw [huv, one_mul]
      exact (hmono hI ht₂.1 hcomb).trans_lt ht₂.2.2
    · have hcomb : u * t₁ + v * t₂ ≤ t₁ := by
        calc u * t₁ + v * t₂ ≤ u * t₁ + v * t₁ := by gcongr
          _ = (u + v) * t₁ := by ring
          _ = t₁ := by rw [huv, one_mul]
      exact (hmono hI ht₁.1 hcomb).trans_lt ht₁.2.2
  exact ⟨hI, hpos, hw_lt⟩

end

end OpenReactionData

end FeliuHelmer
