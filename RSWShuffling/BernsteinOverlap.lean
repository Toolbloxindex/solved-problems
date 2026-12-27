module

public import RSWShuffling.PolyLegendre
public import RSWShuffling.PairSpaces
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-!
# Algebraic Bernstein Map and Legendre Overlap Positivity (Section 4.2-4.3)

Purely algebraic (zero MeasureTheory) formalization of:
- Bivariate polynomials `BivPoly := Polynomial (Polynomial ℚ)` and the simplex Bernstein map
  `bernsteinCoeffQ N P i k` on `0 ≤ i ≤ k ≤ N`,
- Reproducing identity `bernBasis_reconstruct` and injectivity on total degree `≤ N`,
- Discrete overlap `J_N(P, Q)` and the parallelogram identity (`eq:L3`),
- Exact covariance expansion `eq:L4` via finite trinomial expectation over `Fin N → Fin 3`,
- Lemma 8 (`lem_anchor_pos`, `eq:L6`): `J_N(L_p(u), L_r(u) L_s(v)) > 0`,
- Lemma 9 (`lem_neighbor_pos`, `eq:L7`-`eq:L8`): `J_N(L_p(u) L_1(v), L_{p-1}(u) L_2(v)) > 0`.
-/

namespace RSWShuffling

open scoped BigOperators

/-! ## Section 1: Bivariate Polynomials over `ℚ` -/

/-- Bivariate polynomials `ℚ[u][v]`, where the outer indeterminate `X` is `v` and the inner
indeterminate `X` is `u`. -/
abbrev BivPoly := Polynomial (Polynomial ℚ)

/-- Separable product `f(u) * g(v)` in `BivPoly`. -/
noncomputable def sepPoly (f g : Polynomial ℚ) : BivPoly :=
  Polynomial.C f * g.map Polynomial.C

/-- Coefficient of `u^a v^b` in `P : BivPoly`. -/
noncomputable def bivCoeff (P : BivPoly) (a b : ℕ) : ℚ :=
  (P.coeff b).coeff a

/-- Total degree of `P : BivPoly` is at most `N`. -/
def bivTotalDegLe (N : ℕ) (P : BivPoly) : Prop :=
  ∀ a b : ℕ, N < a + b → bivCoeff P a b = 0

/-- Swap variables `u ↔ v` on `BivPoly`. -/
noncomputable def swapBiv (P : BivPoly) : BivPoly :=
  ∑ b ∈ Finset.range (P.natDegree + 1),
    ∑ a ∈ Finset.range ((P.coeff b).natDegree + 1),
      Polynomial.C (Polynomial.monomial b ((P.coeff b).coeff a)) * Polynomial.X ^ a

/-- Algebraic integral over the triangle `0 ≤ u ≤ v ≤ 1`: `∫_0^1 (∫_0^v P(u, v) du) dv`. -/
noncomputable def bivIntTri (P : BivPoly) : ℚ :=
  polyInt01 (∑ b ∈ Finset.range (P.natDegree + 1), Polynomial.X ^ b * polyInt0u (P.coeff b))

/-- Algebraic integral over the unit square `[0, 1]^2`: `∫_0^1 ∫_0^1 P(u, v) du dv`. -/
noncomputable def bivIntSq (P : BivPoly) : ℚ :=
  polyInt01 (∑ b ∈ Finset.range (P.natDegree + 1), Polynomial.C (polyInt01 (P.coeff b)) * Polynomial.X ^ b)

lemma bivCoeff_zero (a b : ℕ) : bivCoeff 0 a b = 0 := by simp [bivCoeff]

lemma bivCoeff_add (P Q : BivPoly) (a b : ℕ) :
    bivCoeff (P + Q) a b = bivCoeff P a b + bivCoeff Q a b := by
  simp [bivCoeff]

lemma bivCoeff_sub (P Q : BivPoly) (a b : ℕ) :
    bivCoeff (P - Q) a b = bivCoeff P a b - bivCoeff Q a b := by
  simp [bivCoeff]

lemma bivCoeff_smul (c : ℚ) (P : BivPoly) (a b : ℕ) :
    bivCoeff (Polynomial.C (Polynomial.C c) * P) a b = c * bivCoeff P a b := by
  simp [bivCoeff, Polynomial.coeff_C_mul]

lemma bivCoeff_sepPoly (f g : Polynomial ℚ) (a b : ℕ) :
    bivCoeff (sepPoly f g) a b = f.coeff a * g.coeff b := by
  unfold bivCoeff sepPoly
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_mul_C]

lemma bivCoeff_monom (h l a b : ℕ) :
    bivCoeff (sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) a b =
      if a = h ∧ b = l then 1 else 0 := by
  rw [bivCoeff_sepPoly, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  by_cases ha : a = h <;> by_cases hb : b = l <;> simp [ha, hb]

lemma bivPoly_ext {P Q : BivPoly} (h : ∀ a b, bivCoeff P a b = bivCoeff Q a b) : P = Q := by
  ext b a
  exact h a b

lemma bivCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → BivPoly) (a b : ℕ) :
    bivCoeff (∑ i ∈ s, f i) a b = ∑ i ∈ s, bivCoeff (f i) a b := by
  unfold bivCoeff
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]

lemma sepPoly_add_left (f₁ f₂ g : Polynomial ℚ) :
    sepPoly (f₁ + f₂) g = sepPoly f₁ g + sepPoly f₂ g := by
  apply bivPoly_ext; intro a b; simp [bivCoeff_add, bivCoeff_sepPoly, add_mul]

lemma sepPoly_add_right (f g₁ g₂ : Polynomial ℚ) :
    sepPoly f (g₁ + g₂) = sepPoly f g₁ + sepPoly f g₂ := by
  apply bivPoly_ext; intro a b; simp [bivCoeff_add, bivCoeff_sepPoly, mul_add]

lemma sepPoly_smul_left (c : ℚ) (f g : Polynomial ℚ) :
    sepPoly (Polynomial.C c * f) g = Polynomial.C (Polynomial.C c) * sepPoly f g := by
  apply bivPoly_ext; intro a b; simp [bivCoeff_smul, bivCoeff_sepPoly, mul_assoc]

lemma sepPoly_smul_right (c : ℚ) (f g : Polynomial ℚ) :
    sepPoly f (Polynomial.C c * g) = Polynomial.C (Polynomial.C c) * sepPoly f g := by
  apply bivPoly_ext; intro a b; simp [bivCoeff_smul, bivCoeff_sepPoly]; ring

lemma sepPoly_mul (f₁ g₁ f₂ g₂ : Polynomial ℚ) :
    sepPoly f₁ g₁ * sepPoly f₂ g₂ = sepPoly (f₁ * f₂) (g₁ * g₂) := by
  unfold sepPoly
  rw [Polynomial.map_mul, Polynomial.C_mul]
  ring

lemma sepPoly_one_one : sepPoly 1 1 = 1 := by
  unfold sepPoly; simp

lemma sepPoly_pow (f g : Polynomial ℚ) (k : ℕ) :
    (sepPoly f g) ^ k = sepPoly (f ^ k) (g ^ k) := by
  induction k with
  | zero => simp [sepPoly_one_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, sepPoly_mul]

lemma bivCoeff_swapBiv (P : BivPoly) (a b : ℕ) :
    bivCoeff (swapBiv P) a b = bivCoeff P b a := by
  unfold swapBiv
  rw [bivCoeff_sum]
  have h1 : ∀ j ∈ Finset.range (P.natDegree + 1),
      bivCoeff (∑ i ∈ Finset.range ((P.coeff j).natDegree + 1),
        Polynomial.C (Polynomial.monomial j ((P.coeff j).coeff i)) * Polynomial.X ^ i) a b =
      if j = a ∧ b < (P.coeff j).natDegree + 1 then (P.coeff j).coeff b else 0 := by
    intro j _
    rw [bivCoeff_sum]
    have hterm : ∀ i ∈ Finset.range ((P.coeff j).natDegree + 1),
        bivCoeff (Polynomial.C (Polynomial.monomial j ((P.coeff j).coeff i)) * Polynomial.X ^ i) a b =
        if i = b ∧ j = a then (P.coeff j).coeff i else 0 := by
      intro i _
      unfold bivCoeff
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hib : b = i
      · subst hib
        rw [ite_eq_left rfl, Polynomial.coeff_monomial_apply]
        by_cases hja : j = a <;> simp [hja]
      · rw [ite_eq_right hib, Polynomial.coeff_zero, ite_eq_right (fun h => hib h.1.symm)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hja : j = a
    · subst hja
      by_cases hb : b < (P.coeff j).natDegree + 1
      · rw [ite_eq_left ⟨rfl, hb⟩, Finset.sum_eq_single b]
        · simp
        · intro i _ hib; simp [hib]
        · intro hnot; exact absurd (Finset.mem_range.mpr hb) hnot
      · rw [ite_eq_right (fun h => hb h.2)]
        apply Finset.sum_eq_zero; intro i hi
        have hlt := Finset.mem_range.mp hi
        rw [ite_eq_right (fun h : i = b ∧ j = j => hb (h.1 ▸ hlt))]
    · rw [ite_eq_right (fun h => hja h.1)]
      apply Finset.sum_eq_zero; intro i _; rw [ite_eq_right (fun h => hja h.2)]
  rw [Finset.sum_congr rfl h1]
  by_cases ha : a < P.natDegree + 1
  · rw [Finset.sum_eq_single a]
    · by_cases hb : b < (P.coeff a).natDegree + 1
      · rw [ite_eq_left ⟨rfl, hb⟩]; rfl
      · rw [ite_eq_right (fun h => hb h.2)]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro j _ hja; rw [ite_eq_right (fun h => hja h.1)]
    · intro hnot; exact absurd (Finset.mem_range.mpr ha) hnot
  · rw [Finset.sum_eq_zero]
    · unfold bivCoeff
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < a), Polynomial.coeff_zero]
    · intro j hj; have hlt := Finset.mem_range.mp hj
      rw [ite_eq_right (fun h : j = a ∧ b < (P.coeff j).natDegree + 1 => ha (h.1 ▸ hlt))]

lemma swapBiv_sepPoly (f g : Polynomial ℚ) :
    swapBiv (sepPoly f g) = sepPoly g f := by
  apply bivPoly_ext; intro a b; rw [bivCoeff_swapBiv, bivCoeff_sepPoly, bivCoeff_sepPoly, mul_comm]

lemma swapBiv_swapBiv (P : BivPoly) : swapBiv (swapBiv P) = P := by
  apply bivPoly_ext; intro a b; rw [bivCoeff_swapBiv, bivCoeff_swapBiv]

lemma swapBiv_add (P Q : BivPoly) : swapBiv (P + Q) = swapBiv P + swapBiv Q := by
  apply bivPoly_ext; intro a b; simp [bivCoeff_add, bivCoeff_swapBiv]

lemma swapBiv_sub (P Q : BivPoly) : swapBiv (P - Q) = swapBiv P - swapBiv Q := by
  apply bivPoly_ext; intro a b; simp [bivCoeff_sub, bivCoeff_swapBiv]

lemma swapBiv_smul (c : ℚ) (P : BivPoly) :
    swapBiv (Polynomial.C (Polynomial.C c) * P) = Polynomial.C (Polynomial.C c) * swapBiv P := by
  apply bivPoly_ext; intro a b; simp [bivCoeff_smul, bivCoeff_swapBiv]

lemma bivTotalDegLe_sepPoly {f g : Polynomial ℚ} {df dg N : ℕ}
    (hf : f.natDegree ≤ df) (hg : g.natDegree ≤ dg) (hsum : df + dg ≤ N) :
    bivTotalDegLe N (sepPoly f g) := by
  intro a b hab
  rw [bivCoeff_sepPoly]
  by_cases ha : df < a
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < a), zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < b), mul_zero]

lemma bivTotalDegLe_add {N : ℕ} {P Q : BivPoly} (hP : bivTotalDegLe N P) (hQ : bivTotalDegLe N Q) :
    bivTotalDegLe N (P + Q) := by
  intro a b hab; rw [bivCoeff_add, hP a b hab, hQ a b hab, add_zero]

lemma bivTotalDegLe_sub {N : ℕ} {P Q : BivPoly} (hP : bivTotalDegLe N P) (hQ : bivTotalDegLe N Q) :
    bivTotalDegLe N (P - Q) := by
  intro a b hab; rw [bivCoeff_sub, hP a b hab, hQ a b hab, sub_zero]

lemma bivTotalDegLe_smul {N : ℕ} (c : ℚ) {P : BivPoly} (hP : bivTotalDegLe N P) :
    bivTotalDegLe N (Polynomial.C (Polynomial.C c) * P) := by
  intro a b hab; rw [bivCoeff_smul, hP a b hab, mul_zero]

lemma bivTotalDegLe_swapBiv {N : ℕ} {P : BivPoly} (hP : bivTotalDegLe N P) :
    bivTotalDegLe N (swapBiv P) := by
  intro a b hab; rw [bivCoeff_swapBiv]; exact hP b a (by omega)

lemma bivPoly_eq_sum_monom {N : ℕ} {P : BivPoly} (hP : bivTotalDegLe N P) :
    P = ∑ h ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1 - h),
      Polynomial.C (Polynomial.C (bivCoeff P h l)) * sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l) := by
  apply bivPoly_ext; intro a b
  rw [bivCoeff_sum]
  have h1 : ∀ h ∈ Finset.range (N + 1),
      bivCoeff (∑ l ∈ Finset.range (N + 1 - h),
        Polynomial.C (Polynomial.C (bivCoeff P h l)) * sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) a b =
      if a = h ∧ b < N + 1 - h then bivCoeff P h b else 0 := by
    intro h _
    rw [bivCoeff_sum]
    have h2 : ∀ l ∈ Finset.range (N + 1 - h),
        bivCoeff (Polynomial.C (Polynomial.C (bivCoeff P h l)) * sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) a b =
        if a = h ∧ b = l then bivCoeff P h l else 0 := by
      intro l _; rw [bivCoeff_smul, bivCoeff_monom]; split_ifs <;> ring
    rw [Finset.sum_congr rfl h2]
    by_cases ha : a = h
    · by_cases hb : b < N + 1 - h
      · rw [ite_eq_left ⟨ha, hb⟩, Finset.sum_eq_single b]
        · simp [ha]
        · intro l _ hlb; rw [ite_eq_right (fun hm => hlb hm.2.symm)]
        · intro hnot; exact absurd (Finset.mem_range.mpr hb) hnot
      · rw [ite_eq_right (fun hm => hb hm.2)]
        apply Finset.sum_eq_zero; intro l hl
        have hlt := Finset.mem_range.mp hl
        rw [ite_eq_right (fun hm : a = h ∧ b = l => hb (hm.2 ▸ hlt))]
    · rw [ite_eq_right (fun hm => ha hm.1)]
      apply Finset.sum_eq_zero; intro l _; rw [ite_eq_right (fun hm => ha hm.1)]
  rw [Finset.sum_congr rfl h1]
  by_cases hab : a + b ≤ N
  · rw [Finset.sum_eq_single a]
    · rw [ite_eq_left ⟨rfl, by omega⟩]
    · intro h _ hha; rw [ite_eq_right (fun hm => hha hm.1.symm)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [hP a b (by omega)]
    symm; apply Finset.sum_eq_zero; intro h _
    rw [ite_eq_right (by rintro ⟨rfl, hlt⟩; omega)]

lemma bivIntTri_eq_sum_of_deg_le (P : BivPoly) (M : ℕ) (hM : P.natDegree ≤ M) :
    bivIntTri P = polyInt01 (∑ b ∈ Finset.range (M + 1), Polynomial.X ^ b * polyInt0u (P.coeff b)) := by
  unfold bivIntTri
  congr 1
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro b _ hb
  have hlt : P.natDegree < b := by
    simp only [Finset.mem_range] at hb; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, polyInt0u_zero, mul_zero]

lemma bivIntTri_add (P Q : BivPoly) : bivIntTri (P + Q) = bivIntTri P + bivIntTri Q := by
  let M := max P.natDegree Q.natDegree
  have hPQ : (P + Q).natDegree ≤ M := le_trans (Polynomial.natDegree_add_le P Q) le_rfl
  rw [bivIntTri_eq_sum_of_deg_le (P + Q) M hPQ,
      bivIntTri_eq_sum_of_deg_le P M (le_max_left _ _),
      bivIntTri_eq_sum_of_deg_le Q M (le_max_right _ _),
      ← polyInt01_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Polynomial.coeff_add, polyInt0u_add, mul_add]

lemma bivIntTri_smul (c : ℚ) (P : BivPoly) :
    bivIntTri (Polynomial.C (Polynomial.C c) * P) = c * bivIntTri P := by
  let M := max (Polynomial.C (Polynomial.C c) * P).natDegree P.natDegree
  rw [bivIntTri_eq_sum_of_deg_le _ M (le_max_left _ _),
      bivIntTri_eq_sum_of_deg_le P M (le_max_right _ _),
      ← polyInt01_C_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hsm : polyInt0u (Polynomial.C c * P.coeff b) = Polynomial.C c * polyInt0u (P.coeff b) := by
    rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, polyInt0u_smul]
  rw [hsm]; ring

lemma bivIntTri_sum {ι : Type*} (s : Finset ι) (f : ι → BivPoly) :
    bivIntTri (∑ i ∈ s, f i) = ∑ i ∈ s, bivIntTri (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bivIntTri, polyInt0u_zero, polyInt01_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bivIntTri_add, ih]

lemma bivIntTri_sepPoly (f g : Polynomial ℚ) :
    bivIntTri (sepPoly f g) = polyInt01 (g * polyInt0u f) := by
  have hdeg : (sepPoly f g).natDegree ≤ g.natDegree := by
    unfold sepPoly
    exact le_trans (Polynomial.natDegree_C_mul_le f _) (Polynomial.natDegree_map_le)
  rw [bivIntTri_eq_sum_of_deg_le _ g.natDegree hdeg]
  congr 1
  have hterm : ∀ b ∈ Finset.range (g.natDegree + 1),
      Polynomial.X ^ b * polyInt0u ((sepPoly f g).coeff b) =
      (Polynomial.C (g.coeff b) * Polynomial.X ^ b) * polyInt0u f := by
    intro b _
    unfold sepPoly
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm f, ← Polynomial.smul_eq_C_mul,
        polyInt0u_smul, Polynomial.smul_eq_C_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  exact (Polynomial.as_sum_range_C_mul_X_pow g).symm

lemma bivIntSq_sepPoly (f g : Polynomial ℚ) :
    bivIntSq (sepPoly f g) = polyInt01 f * polyInt01 g := by
  unfold bivIntSq
  have hdeg : (sepPoly f g).natDegree ≤ g.natDegree := by
    unfold sepPoly
    exact le_trans (Polynomial.natDegree_C_mul_le f _) (Polynomial.natDegree_map_le)
  have hsum : ∑ b ∈ Finset.range ((sepPoly f g).natDegree + 1),
      Polynomial.C (polyInt01 ((sepPoly f g).coeff b)) * Polynomial.X ^ b =
      Polynomial.C (polyInt01 f) * g := by
    have h1 : ∑ b ∈ Finset.range ((sepPoly f g).natDegree + 1),
        Polynomial.C (polyInt01 ((sepPoly f g).coeff b)) * Polynomial.X ^ b =
        ∑ b ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (polyInt01 ((sepPoly f g).coeff b)) * Polynomial.X ^ b := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro b _ hb
      have hlt : (sepPoly f g).natDegree < b := by simp only [Finset.mem_range] at hb; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, polyInt01_zero, map_zero, zero_mul]
    rw [h1]
    have h2 : ∀ b ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (polyInt01 ((sepPoly f g).coeff b)) * Polynomial.X ^ b =
        Polynomial.C (polyInt01 f) * (Polynomial.C (g.coeff b) * Polynomial.X ^ b) := by
      intro b _
      unfold sepPoly
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm f, polyInt01_C_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    congr 1
    exact (Polynomial.as_sum_range_C_mul_X_pow g).symm
  rw [hsum, polyInt01_C_mul]

/-- Fubini integration by parts for `polyInt0u` and `polyIntu1`:
`∫_0^1 P(v) (∫_0^v Q(u) du) dv = ∫_0^1 Q(u) (∫_u^1 P(v) dv) du`. -/
lemma polyInt01_mul_polyInt0u (P Q : Polynomial ℚ) :
    polyInt01 (P * polyInt0u Q) = polyInt01 (Q * polyIntu1 P) := by
  have hderiv : Polynomial.derivative (polyInt0u Q * polyIntu1 P) =
      Q * polyIntu1 P - P * polyInt0u Q := by
    rw [Polynomial.derivative_mul, derivative_polyInt0u, derivative_polyIntu1]
    ring
  have h0 := polyInt01_derivative (polyInt0u Q * polyIntu1 P)
  rw [hderiv, polyInt01_sub] at h0
  simp only [Polynomial.eval_mul, polyInt0u_eval_zero, polyIntu1_eval_one, zero_mul, mul_zero, sub_self] at h0
  linarith

/-- Key Green's function integral identity connecting `bivIntTri` of `u^l (1 - v)^l F(u) G(v)`
plus its `(u ↔ v)` swap directly to `polyInt01 (F * greenInt l G)`! -/
lemma bivIntTri_greenInt_add_swap (l : ℕ) (F G : Polynomial ℚ) :
    bivIntTri (sepPoly (Polynomial.X ^ l * F) ((1 - Polynomial.X) ^ l * G)) +
    bivIntTri (sepPoly (Polynomial.X ^ l * G) ((1 - Polynomial.X) ^ l * F)) =
    polyInt01 (F * greenInt l G) := by
  rw [bivIntTri_sepPoly, bivIntTri_sepPoly,
      polyInt01_mul_polyInt0u ((1 - Polynomial.X) ^ l * G) (Polynomial.X ^ l * F)]
  unfold greenInt
  rw [mul_add, polyInt01_add]
  have h1 : Polynomial.X ^ l * F * polyIntu1 ((1 - Polynomial.X) ^ l * G) =
      F * (Polynomial.X ^ l * polyIntu1 ((1 - Polynomial.X) ^ l * G)) := by ring
  have h2 : (1 - Polynomial.X) ^ l * F * polyInt0u (Polynomial.X ^ l * G) =
      F * ((1 - Polynomial.X) ^ l * polyInt0u (Polynomial.X ^ l * G)) := by ring
  rw [h1, h2, add_comm]

lemma bivIntTri_add_swap_sepPoly (F G : Polynomial ℚ) :
    bivIntTri (sepPoly F G) + bivIntTri (sepPoly G F) = polyInt01 F * polyInt01 G := by
  have h := bivIntTri_greenInt_add_swap 0 F G
  simp only [pow_zero, one_mul] at h
  rw [h]
  unfold greenInt
  simp only [pow_zero, one_mul]
  have hsum : polyInt0u G + polyIntu1 G = Polynomial.C (polyInt01 G) := by
    unfold polyIntu1; ring
  rw [hsum, mul_comm, polyInt01_C_mul, mul_comm]

/-! ## Section 2: Simplex Bernstein Basis, Bernstein Map, and Reconstruction -/

/-- Degree-`N` Bernstein basis polynomial on `0 ≤ u ≤ v ≤ 1`:
`(N! / (i! (k - i)! (N - k)!)) * u^i * (v - u)^(k - i) * (1 - v)^(N - k)`. -/
noncomputable def bernBasisPoly (N i k : ℕ) : BivPoly :=
  let c : ℚ := ((N.factorial : ℕ) : ℚ) /
    (((i.factorial * (k - i).factorial * (N - k).factorial : ℕ) : ℚ))
  Polynomial.C (Polynomial.C c) *
    (sepPoly (Polynomial.X ^ i) ((1 - Polynomial.X) ^ (N - k)) *
      (Polynomial.X - Polynomial.C Polynomial.X) ^ (k - i))

/-- Degree-`N` simplex Bernstein coefficient of `P : BivPoly` at `0 ≤ i ≤ k ≤ N`:
for monomial `u^h v^l`, equals `(i)_h (k - h)_l / (N)_{h + l}`. -/
noncomputable def bernsteinCoeffQ (N : ℕ) (P : BivPoly) (i k : ℕ) : ℚ :=
  ∑ h ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1 - h),
    bivCoeff P h l *
      (((i.descFactorial h * (k - h).descFactorial l : ℕ) : ℚ) /
       ((N.descFactorial (h + l) : ℕ) : ℚ))

/-- Vector in `PairVec n` (`n ≥ 2`, `N = n - 2`) assigning `(i, j) ↦ bernsteinCoeffQ (n - 2) P i (j - 1)`. -/
noncomputable def bernsteinVec {n : ℕ} (_hn : 2 ≤ n) (P : BivPoly) : PairVec n :=
  fun q => (bernsteinCoeffQ (n - 2) P q.1.1.val (q.1.2.val - 1) : ℝ)

lemma bernsteinCoeffQ_zero (N i k : ℕ) : bernsteinCoeffQ N 0 i k = 0 := by
  simp [bernsteinCoeffQ, bivCoeff_zero]

lemma bernsteinCoeffQ_add (N : ℕ) (P Q : BivPoly) (i k : ℕ) :
    bernsteinCoeffQ N (P + Q) i k = bernsteinCoeffQ N P i k + bernsteinCoeffQ N Q i k := by
  unfold bernsteinCoeffQ
  simp only [bivCoeff_add, add_mul, Finset.sum_add_distrib]

lemma bernsteinCoeffQ_sub (N : ℕ) (P Q : BivPoly) (i k : ℕ) :
    bernsteinCoeffQ N (P - Q) i k = bernsteinCoeffQ N P i k - bernsteinCoeffQ N Q i k := by
  unfold bernsteinCoeffQ
  simp only [bivCoeff_sub, sub_mul, Finset.sum_sub_distrib]

lemma bernsteinCoeffQ_smul (N : ℕ) (c : ℚ) (P : BivPoly) (i k : ℕ) :
    bernsteinCoeffQ N (Polynomial.C (Polynomial.C c) * P) i k = c * bernsteinCoeffQ N P i k := by
  unfold bernsteinCoeffQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [bivCoeff_smul]; ring

lemma bernsteinCoeffQ_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → BivPoly) (i k : ℕ) :
    bernsteinCoeffQ N (∑ x ∈ s, f x) i k = ∑ x ∈ s, bernsteinCoeffQ N (f x) i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bernsteinCoeffQ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bernsteinCoeffQ_add, ih]

lemma bernsteinCoeffQ_monom {N h l : ℕ} (hhl : h + l ≤ N) (i k : ℕ) :
    bernsteinCoeffQ N (sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) i k =
      ((i.descFactorial h * (k - h).descFactorial l : ℕ) : ℚ) /
      ((N.descFactorial (h + l) : ℕ) : ℚ) := by
  unfold bernsteinCoeffQ
  rw [Finset.sum_eq_single h]
  · rw [Finset.sum_eq_single l]
    · rw [bivCoeff_monom, ite_eq_left ⟨rfl, rfl⟩, one_mul]
    · intro l' _ hl'; rw [bivCoeff_monom, ite_eq_right (fun hm => hl' hm.2), zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · intro h' _ hh'
    apply Finset.sum_eq_zero; intro l' _
    rw [bivCoeff_monom, ite_eq_right (fun hm => hh' hm.1), zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma descFactorial_mul_factorial_sub {a b : ℕ} (hab : b ≤ a) :
    a.descFactorial b * (a - b).factorial = a.factorial := by
  calc a.descFactorial b * (a - b).factorial
      = a.choose b * b.factorial * (a - b).factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ = a.factorial := Nat.choose_mul_factorial_mul_factorial hab

/-- Exact trinomial integral of `bernBasisPoly N i k` over `0 ≤ u ≤ v ≤ 1`:
equals `1 / ((N + 2) * (N + 1))`, independent of `(i, k)`! -/
lemma bivIntTri_bernBasisPoly {N i k : ℕ} (hik : i ≤ k) (hkN : k ≤ N) :
    bivIntTri (bernBasisPoly N i k) = 1 / (((N + 2) * (N + 1) : ℕ) : ℚ) := by
  unfold bernBasisPoly
  rw [bivIntTri_smul]
  -- Expand `(v - u)^(k - i)` via `add_pow`: `∑_{t=0}^{k-i} C(k-i, t) (-u)^t v^{k-i-t}`!
  have hexp : sepPoly (Polynomial.X ^ i) ((1 - Polynomial.X) ^ (N - k)) *
      (Polynomial.X - Polynomial.C Polynomial.X) ^ (k - i) =
      ∑ t ∈ Finset.range (k - i + 1),
        Polynomial.C (Polynomial.C (((-1 : ℚ) ^ t) * ((k - i).choose t : ℚ))) *
          sepPoly (Polynomial.X ^ (i + t)) (Polynomial.X ^ (k - i - t) * (1 - Polynomial.X) ^ (N - k)) := by
    have hsub : (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial ℚ) : BivPoly) =
        (-Polynomial.C (Polynomial.X : Polynomial ℚ) : BivPoly) + Polynomial.X := by ring
    rw [hsub, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_le : t ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h1 : (-Polynomial.C (Polynomial.X : Polynomial ℚ) : BivPoly) ^ t =
        Polynomial.C (Polynomial.C ((-1 : ℚ) ^ t)) * sepPoly (Polynomial.X ^ t) 1 := by
      have hneg1 : (-Polynomial.C (Polynomial.X : Polynomial ℚ) : BivPoly) = Polynomial.C (-Polynomial.X) := by simp
      rw [hneg1, ← Polynomial.C_pow]
      unfold sepPoly
      rw [Polynomial.map_one, mul_one, ← Polynomial.C_mul]
      congr 1
      have hneg : (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X := by simp
      rw [hneg, mul_pow, ← Polynomial.C_pow]
    have h2 : (Polynomial.X : BivPoly) ^ (k - i - t) = sepPoly 1 (Polynomial.X ^ (k - i - t)) := by
      unfold sepPoly; simp
    have h3 : (((k - i).choose t : ℕ) : BivPoly) =
        Polynomial.C (Polynomial.C (((k - i).choose t : ℚ))) := by
      simp
    rw [h1, h2, h3]
    calc sepPoly (Polynomial.X ^ i) ((1 - Polynomial.X) ^ (N - k)) *
          (Polynomial.C (Polynomial.C ((-1 : ℚ) ^ t)) * sepPoly (Polynomial.X ^ t) 1 *
            sepPoly 1 (Polynomial.X ^ (k - i - t)) * Polynomial.C (Polynomial.C (((k - i).choose t : ℚ))))
        = Polynomial.C (Polynomial.C ((-1 : ℚ) ^ t * ((k - i).choose t : ℚ))) *
            (sepPoly (Polynomial.X ^ i) ((1 - Polynomial.X) ^ (N - k)) *
              sepPoly (Polynomial.X ^ t) 1 * sepPoly 1 (Polynomial.X ^ (k - i - t))) := by
            rw [map_mul, map_mul]; ring
      _ = _ := by
            rw [sepPoly_mul, sepPoly_mul, ← pow_add, mul_one, mul_one, mul_comm ((1 - Polynomial.X) ^ (N - k))]
  rw [hexp, bivIntTri_sum]
  have hterm : ∀ t ∈ Finset.range (k - i + 1),
      bivIntTri (Polynomial.C (Polynomial.C (((-1 : ℚ) ^ t) * ((k - i).choose t : ℚ))) *
        sepPoly (Polynomial.X ^ (i + t)) (Polynomial.X ^ (k - i - t) * (1 - Polynomial.X) ^ (N - k))) =
      (((-1 : ℚ) ^ t * ((k - i).choose t : ℚ)) / ((i + t + 1 : ℕ) : ℚ)) *
        polyInt01 (Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (N - k)) := by
    intro t ht
    have ht_le : t ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [bivIntTri_smul, bivIntTri_sepPoly]
    have hpu : polyInt0u (Polynomial.X ^ (i + t) : Polynomial ℚ) =
        Polynomial.C (1 / ((i + t + 1 : ℕ) : ℚ)) * Polynomial.X ^ (i + t + 1) := by
      ext m
      rw [polyInt0u_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      cases m with
      | zero => simp
      | succ m' =>
          rw [Polynomial.coeff_X_pow]
          by_cases hm : m' = i + t
          · subst hm; simp [div_eq_mul_inv]
          · simp [hm]
    rw [hpu]
    have hpow : Polynomial.X ^ (k - i - t) * (1 - Polynomial.X) ^ (N - k) *
        (Polynomial.C (1 / ((i + t + 1 : ℕ) : ℚ)) * Polynomial.X ^ (i + t + 1)) =
        Polynomial.C (1 / ((i + t + 1 : ℕ) : ℚ)) * (Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (N - k)) := by
      have hexp' : (k - i - t) + (i + t + 1) = k + 1 := by omega
      calc Polynomial.X ^ (k - i - t) * (1 - Polynomial.X) ^ (N - k) *
            (Polynomial.C (1 / ((i + t + 1 : ℕ) : ℚ)) * Polynomial.X ^ (i + t + 1))
          = Polynomial.C (1 / ((i + t + 1 : ℕ) : ℚ)) *
              ((Polynomial.X ^ (k - i - t) * Polynomial.X ^ (i + t + 1)) * (1 - Polynomial.X) ^ (N - k)) := by ring
        _ = _ := by rw [← pow_add, hexp']
    rw [hpow, polyInt01_C_mul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, polyInt01_beta (k + 1) (N - k)]
  -- Evaluate the alternating sum `∑_{t=0}^{k-i} (-1)^t C(k-i, t) / (i + t + 1) = polyInt01 (X^i * (1 - X)^{k - i})`!
  have hbeta_inner :
      (∑ t ∈ Finset.range (k - i + 1), ((-1 : ℚ) ^ t * ((k - i).choose t : ℚ)) / ((i + t + 1 : ℕ) : ℚ)) =
      ((i.factorial * (k - i).factorial : ℕ) : ℚ) / (((k + 1).factorial : ℕ) : ℚ) := by
    have hpoly : (Polynomial.X ^ i * (1 - Polynomial.X) ^ (k - i) : Polynomial ℚ) =
        ∑ t ∈ Finset.range (k - i + 1),
          Polynomial.C ((-1 : ℚ) ^ t * ((k - i).choose t : ℚ)) * Polynomial.X ^ (i + t) := by
      have h1 : (1 - Polynomial.X : Polynomial ℚ) = (-Polynomial.X) + 1 := by ring
      rw [h1, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hneg : (-Polynomial.X : Polynomial ℚ) ^ t = Polynomial.C ((-1 : ℚ) ^ t) * Polynomial.X ^ t := by
        rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X by simp,
            mul_pow, Polynomial.C_pow]
      rw [hneg, one_pow, mul_one, map_mul, Polynomial.C_eq_natCast]
      calc Polynomial.X ^ i * (Polynomial.C ((-1 : ℚ) ^ t) * Polynomial.X ^ t * ↑((k - i).choose t))
          = Polynomial.C ((-1 : ℚ) ^ t) * ↑((k - i).choose t) * (Polynomial.X ^ i * Polynomial.X ^ t) := by ring
        _ = _ := by rw [← pow_add]
    have hpb := polyInt01_beta i (k - i)
    rw [show i + (k - i) + 1 = k + 1 by omega] at hpb
    rw [← hpb, hpoly, polyInt01_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [polyInt01_C_mul, polyInt01_X_pow]; ring
  rw [hbeta_inner, show k + 1 + (N - k) + 1 = N + 2 by omega]
  have hf_N2 : ((N + 2).factorial : ℚ) = ((N + 2 : ℕ) : ℚ) * ((N + 1 : ℕ) : ℚ) * (N.factorial : ℚ) := by
    have h1 : (N + 2).factorial = (N + 2) * (N + 1) * N.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    exact_mod_cast h1
  rw [hf_N2]
  have hne1 : ((i.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (((k - i).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (((N - k).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : (((k + 1).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne5 : ((N.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne6 : ((N + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne7 : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7]

/-- Simplex index set `{(i, k) | 0 ≤ i ≤ k ≤ N}`. -/
def simplexIdx (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun ik => ik.1 ≤ ik.2)

lemma card_simplexIdx (N : ℕ) : (simplexIdx N).card = (N + 2).choose 2 := by
  induction N with
  | zero => decide
  | succ N ih =>
      have hsplit : simplexIdx (N + 1) =
          simplexIdx N ∪ (Finset.range (N + 2)).image (fun i => (i, N + 1)) := by
        ext ⟨i, k⟩
        simp only [simplexIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hk⟩, hik⟩
          by_cases hkN : k = N + 1
          · right; exact ⟨i, by omega, rfl, hkN.symm⟩
          · left; exact ⟨⟨by omega, by omega⟩, hik⟩
        · rintro (⟨⟨hi, hk⟩, hik⟩ | ⟨i', hi', rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, hik⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hd : Disjoint (simplexIdx N) ((Finset.range (N + 2)).image (fun i => (i, N + 1))) := by
        rw [Finset.disjoint_left]; intro ⟨i, k⟩ h1 h2
        rcases Finset.mem_image.mp h2 with ⟨i', _, heq⟩
        have hk : k < N + 1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
        have : k = N + 1 := (congrArg Prod.snd heq).symm
        omega
      rw [hsplit, Finset.card_union_of_disjoint hd, ih,
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_range]
      have hc : (N + 1 + 2).choose 2 = (N + 2).choose 1 + (N + 2).choose 2 := by
        rw [show N + 1 + 2 = (N + 2) + 1 by omega, Nat.choose_succ_succ]
      rw [hc, Nat.choose_one_right]; ring

/-- Reproducing identity on `0 ≤ u ≤ v ≤ 1`: for every `P : BivPoly` of total degree `≤ N`,
`∑_{(i, k) ∈ simplexIdx N} bernsteinCoeffQ N P i k * bernBasisPoly N i k = P`! -/
theorem bernBasis_reconstruct {N : ℕ} {P : BivPoly} (hP : bivTotalDegLe N P) :
    ∑ ik ∈ simplexIdx N, Polynomial.C (Polynomial.C (bernsteinCoeffQ N P ik.1 ik.2)) *
      bernBasisPoly N ik.1 ik.2 = P := by
  -- Prove for monomials `u^h v^l` (`h + l ≤ N`), then extend linearly via `bivPoly_eq_sum_monom`!
  have hmonom : ∀ h l : ℕ, h + l ≤ N →
      ∑ ik ∈ simplexIdx N,
        Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) ik.1 ik.2)) *
          bernBasisPoly N ik.1 ik.2 =
      sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l) := by
    intro h l hhl
    have hcoeff : ∀ ik ∈ simplexIdx N,
        Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) ik.1 ik.2)) *
          bernBasisPoly N ik.1 ik.2 =
        if h ≤ ik.1 ∧ h + l ≤ ik.2 then
          Polynomial.C (Polynomial.C ((((ik.2 - h).choose (ik.1 - h) : ℕ) : ℚ) *
            (((N - h - l).choose (ik.2 - h - l) : ℕ) : ℚ))) *
            (sepPoly (Polynomial.X ^ ik.1) ((1 - Polynomial.X) ^ (N - ik.2)) *
              (Polynomial.X - Polynomial.C Polynomial.X) ^ (ik.2 - ik.1))
        else 0 := by
      intro ⟨i, k⟩ hik
      have hmem := Finset.mem_filter.mp hik
      have hi_le_k : i ≤ k := hmem.2
      have hk_le_N : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hmem.1).2)
      rw [bernsteinCoeffQ_monom hhl]
      unfold bernBasisPoly
      by_cases hcond : h ≤ i ∧ h + l ≤ k
      · rw [ite_eq_left hcond, ← mul_assoc, ← map_mul, ← map_mul]
        congr 3
        -- Exact factorial identity:
        -- `(i)_h (k-h)_l / (N)_{h+l} * N! / (i! (k-i)! (N-k)!) = C(k-h, i-h) * C(N-h-l, k-h-l)`!
        have hdi : i.descFactorial h * (i - h).factorial = i.factorial := descFactorial_mul_factorial_sub hcond.1
        have hdk : (k - h).descFactorial l * (k - h - l).factorial = (k - h).factorial := descFactorial_mul_factorial_sub (by omega)
        have hdN : N.descFactorial (h + l) * (N - (h + l)).factorial = N.factorial := descFactorial_mul_factorial_sub hhl
        have hch1 : (k - h).choose (i - h) * (i - h).factorial * (k - i).factorial = (k - h).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show i - h ≤ k - h by omega)
          rwa [show k - h - (i - h) = k - i by omega] at this
        have hch2 : (N - h - l).choose (k - h - l) * (k - h - l).factorial * (N - k).factorial = (N - h - l).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show k - h - l ≤ N - h - l by omega)
          rwa [show N - h - l - (k - h - l) = N - k by omega] at this
        have hsubN : N - (h + l) = N - h - l := by omega
        rw [hsubN] at hdN
        have hnat : (i.descFactorial h * (k - h).descFactorial l) * N.factorial =
            ((k - h).choose (i - h) * (N - h - l).choose (k - h - l)) *
              (N.descFactorial (h + l) * (i.factorial * (k - i).factorial * (N - k).factorial)) := by
          have hf1 : 0 < (i - h).factorial * (k - h - l).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hf1
          calc (i.descFactorial h * (k - h).descFactorial l) * N.factorial *
                ((i - h).factorial * (k - h - l).factorial)
              = (i.descFactorial h * (i - h).factorial) * ((k - h).descFactorial l * (k - h - l).factorial) *
                  N.factorial := by ring
            _ = i.factorial * (k - h).factorial * (N.descFactorial (h + l) * (N - h - l).factorial) := by
                  rw [hdi, hdk, hdN]
            _ = i.factorial * ((k - h).choose (i - h) * (i - h).factorial * (k - i).factorial) *
                  (N.descFactorial (h + l) * ((N - h - l).choose (k - h - l) * (k - h - l).factorial * (N - k).factorial)) := by
                  rw [← hch1, ← hch2]
            _ = _ := by ring
        have hrat : ((i.descFactorial h * (k - h).descFactorial l : ℕ) : ℚ) * (N.factorial : ℚ) =
            (((k - h).choose (i - h) : ℕ) : ℚ) * (((N - h - l).choose (k - h - l) : ℕ) : ℚ) *
              (((N.descFactorial (h + l) : ℕ) : ℚ) * ((i.factorial * (k - i).factorial * (N - k).factorial : ℕ) : ℚ)) := by
          exact_mod_cast hnat
        have hne1 : ((N.descFactorial (h + l) : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hhl))
        have hne2 : ((i.factorial * (k - i).factorial * (N - k).factorial : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by positivity)
        field_simp [hne1, hne2]
        linarith
      · rw [ite_eq_right hcond]
        have hzero : i.descFactorial h * (k - h).descFactorial l = 0 := by
          by_cases h1 : h ≤ i
          · have h2 : k - h < l := by omega
            rw [Nat.descFactorial_eq_zero_iff_lt.mpr h2, mul_zero]
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), zero_mul]
        rw [hzero, Nat.cast_zero, zero_div, map_zero, map_zero, zero_mul]
    rw [Finset.sum_congr rfl hcoeff]
    -- Reindex surviving terms: `k = h + l + m` (`0 ≤ m ≤ N - h - l`) and `i = h + r` (`0 ≤ r ≤ l + m`)!
    have hreidx :
        (∑ ik ∈ simplexIdx N,
          if h ≤ ik.1 ∧ h + l ≤ ik.2 then
            Polynomial.C (Polynomial.C ((((ik.2 - h).choose (ik.1 - h) : ℕ) : ℚ) *
              (((N - h - l).choose (ik.2 - h - l) : ℕ) : ℚ))) *
              (sepPoly (Polynomial.X ^ ik.1) ((1 - Polynomial.X) ^ (N - ik.2)) *
                (Polynomial.X - Polynomial.C Polynomial.X) ^ (ik.2 - ik.1))
          else 0) =
        ∑ m ∈ Finset.range (N - h - l + 1),
          Polynomial.C (Polynomial.C (((N - h - l).choose m : ℕ) : ℚ)) *
            sepPoly (Polynomial.X ^ h) ((1 - Polynomial.X) ^ (N - h - l - m)) *
            ∑ r ∈ Finset.range (l + m + 1),
              Polynomial.C (Polynomial.C (((l + m).choose r : ℕ) : ℚ)) *
                (Polynomial.C Polynomial.X) ^ r *
                (Polynomial.X - Polynomial.C Polynomial.X) ^ (l + m - r) := by
      -- First restrict to the filtered subset `{ik ∈ simplexIdx N | h ≤ ik.1 ∧ h + l ≤ ik.2}`:
      rw [← Finset.sum_filter]
      have hflat :
          (∑ m ∈ Finset.range (N - h - l + 1),
            Polynomial.C (Polynomial.C (((N - h - l).choose m : ℕ) : ℚ)) *
              sepPoly (Polynomial.X ^ h) ((1 - Polynomial.X) ^ (N - h - l - m)) *
              ∑ r ∈ Finset.range (l + m + 1),
                Polynomial.C (Polynomial.C (((l + m).choose r : ℕ) : ℚ)) *
                  (Polynomial.C Polynomial.X) ^ r *
                  (Polynomial.X - Polynomial.C Polynomial.X) ^ (l + m - r)) =
          ∑ mr ∈ (Finset.range (N - h - l + 1)).sigma (fun m => Finset.range (l + m + 1)),
            Polynomial.C (Polynomial.C (((N - h - l).choose mr.1 : ℕ) : ℚ)) *
              sepPoly (Polynomial.X ^ h) ((1 - Polynomial.X) ^ (N - h - l - mr.1)) *
              (Polynomial.C (Polynomial.C (((l + mr.1).choose mr.2 : ℕ) : ℚ)) *
                (Polynomial.C Polynomial.X) ^ mr.2 *
                (Polynomial.X - Polynomial.C Polynomial.X) ^ (l + mr.1 - mr.2)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
      rw [hflat]
      refine Finset.sum_bij (fun ik _ => ⟨ik.2 - h - l, ik.1 - h⟩) ?_ ?_ ?_ ?_
      · intro ⟨i, k⟩ hik
        rcases Finset.mem_filter.mp hik with ⟨hsimp, h1, h2⟩
        rcases Finset.mem_filter.mp hsimp with ⟨hprod, hik'⟩
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hprod).2)
        dsimp only at h1 h2 hik'
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩
      · intro ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq
        rcases Finset.mem_filter.mp h₁ with ⟨_, ha1, hb1⟩
        rcases Finset.mem_filter.mp h₂ with ⟨_, ha2, hb2⟩
        have hfst : k₁ - h - l = k₂ - h - l := congrArg Sigma.fst heq
        have hsnd : i₁ - h = i₂ - h := by
          have := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq; exact this
        dsimp only at ha1 hb1 ha2 hb2
        exact Prod.ext (by omega) (by omega)
      · intro ⟨m, r⟩ hmr
        rcases Finset.mem_sigma.mp hmr with ⟨hm, hr⟩
        have hm' : m ≤ N - h - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hr' : r ≤ l + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        refine ⟨(h + r, h + l + m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by dsimp only; omega⟩, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
        exact Sigma.ext (by dsimp only; omega) (by apply heq_of_eq; dsimp only; omega)
      · intro ⟨i, k⟩ hik
        rcases Finset.mem_filter.mp hik with ⟨hsimp, h1, h2⟩
        have hik' : i ≤ k := (Finset.mem_filter.mp hsimp).2
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hsimp).1).2)
        dsimp only at h1 h2 hik' ⊢
        have e1 : l + (k - h - l) = k - h := by omega
        have e2 : N - h - l - (k - h - l) = N - k := by omega
        have e3 : l + (k - h - l) - (i - h) = k - i := by omega
        rw [e1, e2]
        have e3' : k - h - (i - h) = k - i := by omega
        rw [e3']
        have hXpow : sepPoly (Polynomial.X ^ h) ((1 - Polynomial.X) ^ (N - k)) * (Polynomial.C Polynomial.X) ^ (i - h) =
            sepPoly (Polynomial.X ^ i) ((1 - Polynomial.X) ^ (N - k)) := by
          unfold sepPoly
          have h3 : ∀ A B C : BivPoly, A * B * C = (A * C) * B := fun _ _ _ => by ring
          rw [← Polynomial.C_pow, h3, ← Polynomial.C_mul, ← pow_add, show h + (i - h) = i by omega]
        rw [map_mul, map_mul, ← hXpow]
        have hre : ∀ c1 c2 s x v : BivPoly,
            (c1 * c2) * ((s * x) * v) = c2 * s * (c1 * x * v) := fun _ _ _ _ _ => by ring
        exact hre _ _ _ _ _
    rw [hreidx]
    -- Inner sum is `(u + (v - u))^(l + m) = v^(l + m)`, outer sum is `u^h v^l (v + (1 - v))^(N - h - l) = u^h v^l`!
    have hinner : ∀ m : ℕ,
        (∑ r ∈ Finset.range (l + m + 1),
          Polynomial.C (Polynomial.C (((l + m).choose r : ℕ) : ℚ)) *
            (Polynomial.C Polynomial.X) ^ r *
            (Polynomial.X - Polynomial.C Polynomial.X) ^ (l + m - r)) =
        (Polynomial.X : BivPoly) ^ (l + m) := by
      intro m
      have hb := add_pow (Polynomial.C Polynomial.X : BivPoly) (Polynomial.X - Polynomial.C Polynomial.X) (l + m)
      rw [add_sub_cancel] at hb
      rw [hb]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hc : (((l + m).choose r : ℕ) : BivPoly) = Polynomial.C (Polynomial.C (((l + m).choose r : ℕ) : ℚ)) := by
        simp
      rw [hc]; ring
    simp_rw [hinner]
    have houter :
        (∑ m ∈ Finset.range (N - h - l + 1),
          Polynomial.C (Polynomial.C (((N - h - l).choose m : ℕ) : ℚ)) *
            sepPoly (Polynomial.X ^ h) ((1 - Polynomial.X) ^ (N - h - l - m)) *
            (Polynomial.X : BivPoly) ^ (l + m)) =
        sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l) *
          (∑ m ∈ Finset.range (N - h - l + 1),
            (Polynomial.X : BivPoly) ^ m * (1 - Polynomial.X : BivPoly) ^ (N - h - l - m) *
              (((N - h - l).choose m : ℕ) : BivPoly)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : sepPoly (Polynomial.X ^ h) ((1 - Polynomial.X) ^ (N - h - l - m)) =
          Polynomial.C (Polynomial.X ^ h) * (1 - Polynomial.X : BivPoly) ^ (N - h - l - m) := by
        unfold sepPoly; simp
      have h2 : sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l) =
          Polynomial.C (Polynomial.X ^ h) * (Polynomial.X : BivPoly) ^ l := by
        unfold sepPoly; simp
      have hc : (((N - h - l).choose m : ℕ) : BivPoly) =
          Polynomial.C (Polynomial.C (((N - h - l).choose m : ℕ) : ℚ)) := by simp
      rw [h1, h2, hc, pow_add]; ring
    rw [houter, ← add_pow, add_sub_cancel, one_pow, mul_one]
  -- Linear extension to arbitrary `P` of total degree `≤ N`:
  conv_rhs => rw [bivPoly_eq_sum_monom hP]
  conv_lhs =>
    arg 2; ext ik
    rw [bivPoly_eq_sum_monom hP]
  simp_rw [bernsteinCoeffQ_sum, bernsteinCoeffQ_smul]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hhl : h + l ≤ N := by
    have h1 := Finset.mem_range.mp hh
    have h2 := Finset.mem_range.mp hl
    omega
  conv_rhs => rw [← hmonom h l hhl]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ik _ => ?_
  rw [map_mul, map_mul]; ring

/-- Injectivity of `bernsteinCoeffQ N` on bivariate polynomials of total degree `≤ N`. -/
lemma bernsteinCoeffQ_injective {N : ℕ} {P Q : BivPoly}
    (hP : bivTotalDegLe N P) (hQ : bivTotalDegLe N Q)
    (heq : ∀ i k, i ≤ k → k ≤ N → bernsteinCoeffQ N P i k = bernsteinCoeffQ N Q i k) :
    P = Q := by
  rw [← bernBasis_reconstruct hP, ← bernBasis_reconstruct hQ]
  refine Finset.sum_congr rfl fun ⟨i, k⟩ hik => ?_
  have hmem := Finset.mem_filter.mp hik
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hmem.1).2)
  rw [heq i k hmem.2 hkN]

/-! ## Section 3: Discrete Overlap `J_N(P, Q)` and Parallelogram Identity (`eq:L3`) -/

/-- Discrete Bernstein overlap bilinear form `J_N(P, Q) ∈ ℚ` (`eq:L3`). -/
noncomputable def J_N (N : ℕ) (P Q : BivPoly) : ℚ :=
  (1 / (2 * (((N + 2).choose 2 : ℕ) : ℚ))) *
    ∑ ik ∈ simplexIdx N,
      (bernsteinCoeffQ N P ik.1 ik.2 * bernsteinCoeffQ N Q ik.1 ik.2 +
       bernsteinCoeffQ N (swapBiv P) ik.1 ik.2 * bernsteinCoeffQ N (swapBiv Q) ik.1 ik.2)

/-- Folded Bernstein-Legendre basis vector `B^eps_{r, s} = β_N(L_r(u) L_s(v) + eps L_s(u) L_r(v))`
in `PairVec n` (`n ≥ 2`). -/
noncomputable def foldedLegPoly (eps : ℚ) (r s : ℕ) : BivPoly :=
  sepPoly (shiftLeg r) (shiftLeg s) + Polynomial.C (Polynomial.C eps) * sepPoly (shiftLeg s) (shiftLeg r)

noncomputable def foldedLegVec {n : ℕ} (hn : 2 ≤ n) (eps : ℚ) (r s : ℕ) : PairVec n :=
  bernsteinVec hn (foldedLegPoly eps r s)

/-- **Parallelogram Identity (`eq:L3`)**:
`4 * C(N + 2, 2) * J_N(L_r(u) L_s(v), L_{r'}(u) L_{s'}(v)) = ⟨B^+_{r, s}, B^+_{r', s'}⟩ + ⟨B^-_{r, s}, B^-_{r', s'}⟩`. -/
theorem J_N_parallelogram {n : ℕ} (hn : 2 ≤ n) (r s r' s' : ℕ) :
    4 * (((n : ℕ).choose 2 : ℕ) : ℝ) *
      (J_N (n - 2) (sepPoly (shiftLeg r) (shiftLeg s)) (sepPoly (shiftLeg r') (shiftLeg s')) : ℝ) =
    pairDot (foldedLegVec hn 1 r s) (foldedLegVec hn 1 r' s') +
    pairDot (foldedLegVec hn (-1) r s) (foldedLegVec hn (-1) r' s') := by
  set N := n - 2
  have hN2 : N + 2 = n := by omega
  have hch_ne : (((N + 2).choose 2 : ℕ) : ℝ) ≠ 0 := by
    rw [hN2]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hn))
  -- Reindex `PairIdx n` onto `simplexIdx N` via `q ↦ (q.1.1.val, q.1.2.val - 1)`!
  have hbij : ∀ (F : ℕ → ℕ → ℝ),
      (∑ q : PairIdx n, F q.1.1.val (q.1.2.val - 1)) = ∑ ik ∈ simplexIdx N, F ik.1 ik.2 := by
    intro F
    refine Finset.sum_bij (fun q _ => (q.1.1.val, q.1.2.val - 1)) ?_ ?_ ?_ ?_
    · intro q _
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by have := q.1.1.isLt; have := q.1.2.isLt; have := q.2; omega),
         Finset.mem_range.mpr (by have := q.1.2.isLt; have := q.2; omega)⟩,
        by have := q.2; omega⟩
    · intro q₁ _ q₂ _ heq
      have h1 : q₁.1.1.val = q₂.1.1.val := congrArg Prod.fst heq
      have h2 : q₁.1.2.val - 1 = q₂.1.2.val - 1 := congrArg Prod.snd heq
      have hq1 : 0 < q₁.1.2.val := by have := q₁.2; omega
      have hq2 : 0 < q₂.1.2.val := by have := q₂.2; omega
      exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext (by omega)))
    · intro ⟨i, k⟩ hik
      rcases Finset.mem_filter.mp hik with ⟨hprod, hik'⟩
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hprod).2)
      refine ⟨⟨(⟨i, by omega⟩, ⟨k + 1, by omega⟩), by simp [Fin.lt_def]; omega⟩, Finset.mem_univ _, ?_⟩
      simp
    · intro q _; rfl
  unfold pairDot foldedLegVec bernsteinVec foldedLegPoly
  rw [← Finset.sum_add_distrib,
      hbij (fun i k =>
        (bernsteinCoeffQ N (sepPoly (shiftLeg r) (shiftLeg s) + Polynomial.C (Polynomial.C 1) * sepPoly (shiftLeg s) (shiftLeg r)) i k : ℝ) *
        (bernsteinCoeffQ N (sepPoly (shiftLeg r') (shiftLeg s') + Polynomial.C (Polynomial.C 1) * sepPoly (shiftLeg s') (shiftLeg r')) i k : ℝ) +
        (bernsteinCoeffQ N (sepPoly (shiftLeg r) (shiftLeg s) + Polynomial.C (Polynomial.C (-1)) * sepPoly (shiftLeg s) (shiftLeg r)) i k : ℝ) *
        (bernsteinCoeffQ N (sepPoly (shiftLeg r') (shiftLeg s') + Polynomial.C (Polynomial.C (-1)) * sepPoly (shiftLeg s') (shiftLeg r')) i k : ℝ))]
  unfold J_N
  push_cast
  rw [hN2]
  have hcancel : 4 * ((n.choose 2 : ℕ) : ℝ) * ((1 / (2 * ((n.choose 2 : ℕ) : ℝ))) *
      ∑ x ∈ simplexIdx N,
        ((bernsteinCoeffQ N (sepPoly (shiftLeg r) (shiftLeg s)) x.1 x.2 : ℝ) *
          (bernsteinCoeffQ N (sepPoly (shiftLeg r') (shiftLeg s')) x.1 x.2 : ℝ) +
         (bernsteinCoeffQ N (swapBiv (sepPoly (shiftLeg r) (shiftLeg s))) x.1 x.2 : ℝ) *
          (bernsteinCoeffQ N (swapBiv (sepPoly (shiftLeg r') (shiftLeg s'))) x.1 x.2 : ℝ))) =
      2 * ∑ x ∈ simplexIdx N,
        ((bernsteinCoeffQ N (sepPoly (shiftLeg r) (shiftLeg s)) x.1 x.2 : ℝ) *
          (bernsteinCoeffQ N (sepPoly (shiftLeg r') (shiftLeg s')) x.1 x.2 : ℝ) +
         (bernsteinCoeffQ N (sepPoly (shiftLeg s) (shiftLeg r)) x.1 x.2 : ℝ) *
          (bernsteinCoeffQ N (sepPoly (shiftLeg s') (shiftLeg r')) x.1 x.2 : ℝ)) := by
    rw [swapBiv_sepPoly, swapBiv_sepPoly]
    have hch_ne' : ((n.choose 2 : ℕ) : ℝ) ≠ 0 := by rwa [hN2] at hch_ne
    field_simp [hch_ne']; ring
  rw [hcancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ik _ => ?_
  simp only [bernsteinCoeffQ_add, bernsteinCoeffQ_smul]
  push_cast
  ring

/-! ## Section 4: Finite Trinomial Expectation and Covariance Expansion (`eq:L4`) -/

/-- The three symbolic trinomial weights on `0 ≤ u ≤ v ≤ 1`:
`w 0 = u`, `w 1 = v - u`, `w 2 = 1 - v` in `BivPoly` (summing to `1`). -/
noncomputable def triW : Fin 3 → BivPoly
  | ⟨0, _⟩ => Polynomial.C Polynomial.X
  | ⟨1, _⟩ => Polynomial.X - Polynomial.C Polynomial.X
  | ⟨2, _⟩ => 1 - Polynomial.X

lemma sum_triW : ∑ c : Fin 3, triW c = 1 := by
  rw [Fin.sum_univ_three]; unfold triW; ring

/-- Symbolic indicator `X_t = 1_{ω t = 0}` and `Y_t = 1_{ω t ≤ 1}` in `BivPoly`. -/
noncomputable def indX (c : Fin 3) : BivPoly := if c.val = 0 then 1 else 0
noncomputable def indY (c : Fin 3) : BivPoly := if c.val ≤ 1 then 1 else 0

/-- Centered indicators `ΔX = X - u` and `ΔY = Y - v` in `BivPoly`. -/
noncomputable def centX (c : Fin 3) : BivPoly := indX c - Polynomial.C Polynomial.X
noncomputable def centY (c : Fin 3) : BivPoly := indY c - Polynomial.X

lemma tri_exp1_centX : ∑ c : Fin 3, triW c * centX c = 0 := by
  rw [Fin.sum_univ_three]; unfold triW centX indX; simp; ring

lemma tri_exp1_centY : ∑ c : Fin 3, triW c * centY c = 0 := by
  rw [Fin.sum_univ_three]; unfold triW centY indY; simp; ring

lemma tri_exp1_centX_sq :
    ∑ c : Fin 3, triW c * (centX c * centX c) = sepPoly weightA 1 := by
  rw [Fin.sum_univ_three]; unfold triW centX indX sepPoly weightA; simp; ring

lemma tri_exp1_centY_sq :
    ∑ c : Fin 3, triW c * (centY c * centY c) = sepPoly 1 weightA := by
  rw [Fin.sum_univ_three]; unfold triW centY indY sepPoly weightA; simp; ring

lemma tri_exp1_centX_centY :
    ∑ c : Fin 3, triW c * (centX c * centY c) = sepPoly Polynomial.X (1 - Polynomial.X) := by
  rw [Fin.sum_univ_three]; unfold triW centX centY indX indY sepPoly; simp; ring

/-- Formal trinomial expectation over `ω : Fin N → Fin 3` in `BivPoly`. -/
noncomputable def formalExp (N : ℕ) (g : (Fin N → Fin 3) → BivPoly) : BivPoly :=
  ∑ ω : Fin N → Fin 3, (∏ t : Fin N, triW (ω t)) * g ω

/-- Factorization of `formalExp N` across independent coordinates `t : Fin N`! -/
lemma formalExp_prod (N : ℕ) (f : Fin N → Fin 3 → BivPoly) :
    formalExp N (fun ω => ∏ t : Fin N, f t (ω t)) =
      ∏ t : Fin N, ∑ c : Fin 3, triW c * f t c := by
  unfold formalExp
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t c => triW c * f t c)).symm

/-- Number of words `ω : Fin N → Fin 3` with `i` zeros and `k` entries `≤ 1` (`0 ≤ i ≤ k ≤ N`)
equals `N! / (i! (k - i)! (N - k)!)`, so `formalExp N` of a function depending only on `(i, k)`
equals `∑_{(i, k) ∈ simplexIdx N} f(i, k) * bernBasisPoly N i k`! -/
lemma formalExp_of_counts (N : ℕ) (f : ℕ → ℕ → ℚ) :
    formalExp N (fun ω =>
      Polynomial.C (Polynomial.C (f (Finset.univ.filter (fun t => (ω t).val = 0)).card
                                    (Finset.univ.filter (fun t => (ω t).val ≤ 1)).card))) =
    ∑ ik ∈ simplexIdx N, Polynomial.C (Polynomial.C (f ik.1 ik.2)) * bernBasisPoly N ik.1 ik.2 := by
  let cnt (ω : Fin N → Fin 3) : ℕ × ℕ :=
    ((Finset.univ.filter (fun t => (ω t).val = 0)).card,
     (Finset.univ.filter (fun t => (ω t).val ≤ 1)).card)
  have hmaps : ∀ ω ∈ (Finset.univ : Finset (Fin N → Fin 3)), cnt ω ∈ simplexIdx N := by
    intro ω _
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, ?_⟩
    · dsimp only [cnt]; exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))
    · dsimp only [cnt]; exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))
    · dsimp only [cnt]; exact Finset.card_le_card (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp ht).2; omega⟩)
  unfold formalExp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨i, k⟩ hik => ?_
  rcases Finset.mem_filter.mp hik with ⟨hprod, hik'⟩
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hprod).2)
  -- Every `ω` in the fiber has the EXACT SAME product `∏ t, triW (ω t)`!
  have hprod_eq : ∀ ω ∈ (Finset.univ : Finset (Fin N → Fin 3)).filter (fun ω => cnt ω = (i, k)),
      (∏ t : Fin N, triW (ω t)) * Polynomial.C (Polynomial.C (f (cnt ω).1 (cnt ω).2)) =
      Polynomial.C (Polynomial.C (f i k)) *
        (sepPoly (Polynomial.X ^ i) ((1 - Polynomial.X) ^ (N - k)) *
          (Polynomial.X - Polynomial.C Polynomial.X) ^ (k - i)) := by
    intro ω hω
    have hc := (Finset.mem_filter.mp hω).2
    have hc0 : (Finset.univ.filter (fun t => (ω t).val = 0)).card = i := congrArg Prod.fst hc
    have hc01 : (Finset.univ.filter (fun t => (ω t).val ≤ 1)).card = k := congrArg Prod.snd hc
    have hc1 : (Finset.univ.filter (fun t => (ω t).val = 1)).card = k - i := by
      have hd : Disjoint (Finset.univ.filter (fun t => (ω t).val = 0))
          (Finset.univ.filter (fun t => (ω t).val = 1)) := by
        rw [Finset.disjoint_left]; intro t h0 h1
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
      have hu : Finset.univ.filter (fun t => (ω t).val = 0) ∪
          Finset.univ.filter (fun t => (ω t).val = 1) =
          Finset.univ.filter (fun t => (ω t).val ≤ 1) := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hcard := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, hc0, hc01] at hcard; omega
    have hc2 : (Finset.univ.filter (fun t => (ω t).val = 2)).card = N - k := by
      have hd : Disjoint (Finset.univ.filter (fun t => (ω t).val ≤ 1))
          (Finset.univ.filter (fun t => (ω t).val = 2)) := by
        rw [Finset.disjoint_left]; intro t h0 h1
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
      have hu : Finset.univ.filter (fun t => (ω t).val ≤ 1) ∪
          Finset.univ.filter (fun t => (ω t).val = 2) = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := (ω t).isLt; omega
      have hcard := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, hc01, Finset.card_univ, Fintype.card_fin] at hcard; omega
    -- Split `∏ t, triW (ω t)` over the three color fibers `0, 1, 2`!
    have hsplit : ∏ t : Fin N, triW (ω t) =
        (∏ t ∈ Finset.univ.filter (fun t => (ω t).val = 0), triW (ω t)) *
        (∏ t ∈ Finset.univ.filter (fun t => (ω t).val = 1), triW (ω t)) *
        (∏ t ∈ Finset.univ.filter (fun t => (ω t).val = 2), triW (ω t)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t => (ω t).val ≤ 1)]
      have hf2 : Finset.univ.filter (fun t => ¬ (ω t).val ≤ 1) = Finset.univ.filter (fun t => (ω t).val = 2) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := (ω t).isLt; omega
      rw [hf2]; congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun t => (ω t).val ≤ 1)) (fun t => (ω t).val = 0)]
      congr 1
      · congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hsplit]
    have hp0 : ∏ t ∈ Finset.univ.filter (fun t => (ω t).val = 0), triW (ω t) = (Polynomial.C Polynomial.X : BivPoly) ^ i := by
      have : ∀ t ∈ Finset.univ.filter (fun t => (ω t).val = 0), triW (ω t) = Polynomial.C Polynomial.X := by
        intro t ht; have h0 := (Finset.mem_filter.mp ht).2
        have hfin : ω t = ⟨0, by omega⟩ := Fin.ext h0; rw [hfin]; rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const, hc0]
    have hp1 : ∏ t ∈ Finset.univ.filter (fun t => (ω t).val = 1), triW (ω t) =
        (Polynomial.X - Polynomial.C Polynomial.X : BivPoly) ^ (k - i) := by
      have : ∀ t ∈ Finset.univ.filter (fun t => (ω t).val = 1), triW (ω t) = Polynomial.X - Polynomial.C Polynomial.X := by
        intro t ht; have h1 := (Finset.mem_filter.mp ht).2
        have hfin : ω t = ⟨1, by omega⟩ := Fin.ext h1; rw [hfin]; rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const, hc1]
    have hp2 : ∏ t ∈ Finset.univ.filter (fun t => (ω t).val = 2), triW (ω t) = (1 - Polynomial.X : BivPoly) ^ (N - k) := by
      have : ∀ t ∈ Finset.univ.filter (fun t => (ω t).val = 2), triW (ω t) = 1 - Polynomial.X := by
        intro t ht; have h2 := (Finset.mem_filter.mp ht).2
        have hfin : ω t = ⟨2, by omega⟩ := Fin.ext h2; rw [hfin]; rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const, hc2]
    rw [hp0, hp1, hp2, hc]
    have hsep : sepPoly (Polynomial.X ^ i) ((1 - Polynomial.X) ^ (N - k)) =
        (Polynomial.C Polynomial.X : BivPoly) ^ i * (1 - Polynomial.X : BivPoly) ^ (N - k) := by
      unfold sepPoly; simp
    rw [hsep]; ring
  rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
  -- Count the fiber size: choosing `S_0` (size `i`) inside `S_01` (size `k`) inside `Fin N`: `C(N, k) * C(k, i)`!
  have hfib_card :
      ((Finset.univ : Finset (Fin N → Fin 3)).filter (fun ω => cnt ω = (i, k))).card =
      N.choose k * k.choose i := by
    let Pairs := (Finset.univ.powersetCard k).sigma (fun S : Finset (Fin N) => S.powersetCard i)
    have hP_card : Pairs.card = N.choose k * k.choose i := by
      rw [Finset.card_sigma]
      have h1 : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (S.powersetCard i).card = k.choose i := by
        intro S hS; rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    rw [← hP_card]
    refine Finset.card_bij (fun ω _ =>
      ⟨Finset.univ.filter (fun t => (ω t).val ≤ 1), Finset.univ.filter (fun t => (ω t).val = 0)⟩) ?_ ?_ ?_
    · intro ω hω
      have hc := (Finset.mem_filter.mp hω).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, congrArg Prod.snd hc⟩,
        Finset.mem_powersetCard.mpr ⟨?_, congrArg Prod.fst hc⟩⟩
      intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp ht).2; omega⟩
    · intro ω₁ _ ω₂ _ heq
      have h01 : Finset.univ.filter (fun t => (ω₁ t).val ≤ 1) = Finset.univ.filter (fun t => (ω₂ t).val ≤ 1) :=
        congrArg Sigma.fst heq
      have h0 : Finset.univ.filter (fun t => (ω₁ t).val = 0) = Finset.univ.filter (fun t => (ω₂ t).val = 0) :=
        congrArg (fun x : Σ _ : Finset (Fin N), Finset (Fin N) => x.2) heq
      funext t
      have h0_iff : (ω₁ t).val = 0 ↔ (ω₂ t).val = 0 := by have := Finset.ext_iff.mp h0 t; simpa using this
      have h01_iff : (ω₁ t).val ≤ 1 ↔ (ω₂ t).val ≤ 1 := by have := Finset.ext_iff.mp h01 t; simpa using this
      have hlt1 := (ω₁ t).isLt; have hlt2 := (ω₂ t).isLt
      exact Fin.ext (by omega)
    · intro ⟨S, T⟩ hST
      rcases Finset.mem_sigma.mp hST with ⟨hS, hT⟩
      rcases Finset.mem_powersetCard.mp hS with ⟨_, hSc⟩
      rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTc⟩
      let ω : Fin N → Fin 3 := fun t => if t ∈ T then ⟨0, by omega⟩ else if t ∈ S then ⟨1, by omega⟩ else ⟨2, by omega⟩
      have h0 : Finset.univ.filter (fun t => (ω t).val = 0) = T := by
        ext t; dsimp only [ω]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 h2 <;> simp [h1]
      have h01 : Finset.univ.filter (fun t => (ω t).val ≤ 1) = S := by
        ext t; dsimp only [ω]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 h2
        · simp [hTS h1]
        · simp [h2]
        · simp [h2]
      refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Prod.ext (by dsimp only [cnt]; rw [h0, hTc]) (by dsimp only [cnt]; rw [h01, hSc])⟩,
        Sigma.ext h01 (heq_of_eq h0)⟩
  rw [hfib_card]
  unfold bernBasisPoly
  have htrinom : ((N.choose k * k.choose i : ℕ) : ℚ) =
      ((N.factorial : ℕ) : ℚ) / (((i.factorial * (k - i).factorial * (N - k).factorial : ℕ) : ℚ)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hkN
    have h2 := Nat.choose_mul_factorial_mul_factorial hik'
    have hnat : (N.choose k * k.choose i) * (i.factorial * (k - i).factorial * (N - k).factorial) = N.factorial := by
      calc (N.choose k * k.choose i) * (i.factorial * (k - i).factorial * (N - k).factorial)
          = N.choose k * (k.choose i * i.factorial * (k - i).factorial) * (N - k).factorial := by ring
        _ = N.choose k * k.factorial * (N - k).factorial := by rw [h2]
        _ = N.factorial := h1
    have hne : ((i.factorial * (k - i).factorial * (N - k).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by positivity)
    exact (eq_div_iff hne).mpr (by exact_mod_cast hnat)
  have hcast : ((N.choose k * k.choose i : ℕ) : BivPoly) =
      Polynomial.C (Polynomial.C ((N.choose k * k.choose i : ℕ) : ℚ)) := by simp
  rw [hcast, htrinom]
  ring

/-- Average of `(∏_{r < a} ΔX_{ψ r}) * (∏_{s < b} ΔY_{ψ (a + s)})` over all injections
`ψ : Fin (a + b) ↪ Fin N`! -/
noncomputable def centAvg (N a b : ℕ) (ω : Fin N → Fin 3) : BivPoly :=
  Polynomial.C (Polynomial.C (((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹)) *
    ∑ ψ : Fin (a + b) ↪ Fin N,
      (∏ r : Fin a, centX (ω (ψ ⟨r.val, by omega⟩))) *
      (∏ s : Fin b, centY (ω (ψ ⟨a + s.val, by omega⟩)))

/-- Average of `(∏_{r < h} X_{φ r}) * (∏_{s < l} Y_{φ (h + s)})` over all injections
`φ : Fin (h + l) ↪ Fin N` equals `bernsteinCoeffQ N (u^h v^l) i k`! -/
lemma rawAvg_eq_bernsteinCoeffQ {N h l : ℕ} (hhl : h + l ≤ N) (ω : Fin N → Fin 3) :
    let i := (Finset.univ.filter (fun t => (ω t).val = 0)).card
    let k := (Finset.univ.filter (fun t => (ω t).val ≤ 1)).card
    Polynomial.C (Polynomial.C (((N.descFactorial (h + l) : ℕ) : ℚ)⁻¹)) *
      (∑ φ : Fin (h + l) ↪ Fin N,
        (∏ r : Fin h, indX (ω (φ ⟨r.val, by omega⟩))) *
        (∏ s : Fin l, indY (ω (φ ⟨h + s.val, by omega⟩)))) =
    Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) i k)) := by
  intro i k
  rw [bernsteinCoeffQ_monom hhl]
  -- Each injection term is `1` if the first `h` land in `S0` (`ω t = 0`) and the last `l` in `S01` (`ω t ≤ 1`), else `0`!
  let S0 := Finset.univ.filter (fun t : Fin N => (ω t).val = 0)
  let S01 := Finset.univ.filter (fun t : Fin N => (ω t).val ≤ 1)
  have hS0_sub : S0 ⊆ S01 := fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have := (Finset.mem_filter.mp ht).2; omega⟩
  have hterm : ∀ φ : Fin (h + l) ↪ Fin N,
      (∏ r : Fin h, indX (ω (φ ⟨r.val, by omega⟩))) *
      (∏ s : Fin l, indY (ω (φ ⟨h + s.val, by omega⟩))) =
      if (∀ r : Fin h, φ ⟨r.val, by omega⟩ ∈ S0) ∧ (∀ s : Fin l, φ ⟨h + s.val, by omega⟩ ∈ S01)
      then 1 else 0 := by
    intro φ
    by_cases hcond : (∀ r : Fin h, φ ⟨r.val, by omega⟩ ∈ S0) ∧ (∀ s : Fin l, φ ⟨h + s.val, by omega⟩ ∈ S01)
    · rw [ite_eq_left hcond]
      have h1 : ∀ r : Fin h, indX (ω (φ ⟨r.val, by omega⟩)) = 1 := fun r => by
        unfold indX; rw [ite_eq_left (Finset.mem_filter.mp (hcond.1 r)).2]
      have h2 : ∀ s : Fin l, indY (ω (φ ⟨h + s.val, by omega⟩)) = 1 := fun s => by
        unfold indY; rw [ite_eq_left (Finset.mem_filter.mp (hcond.2 s)).2]
      simp [h1, h2]
    · rw [ite_eq_right hcond]
      by_cases h1 : ∀ r : Fin h, φ ⟨r.val, by omega⟩ ∈ S0
      · have h2 : ∃ s : Fin l, φ ⟨h + s.val, by omega⟩ ∉ S01 := by
          by_contra hall; push Not at hall; exact hcond ⟨h1, hall⟩
        rcases h2 with ⟨s0, hs0⟩
        have hz : indY (ω (φ ⟨h + s0.val, by omega⟩)) = 0 := by
          unfold indY; rw [ite_eq_right (fun hm => hs0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))]
        rw [Finset.prod_eq_zero (Finset.mem_univ s0) hz, mul_zero]
      · have h1' : ∃ r : Fin h, φ ⟨r.val, by omega⟩ ∉ S0 := by
          by_contra hall; push Not at hall; exact h1 hall
        rcases h1' with ⟨r0, hr0⟩
        have hz : indX (ω (φ ⟨r0.val, by omega⟩)) = 0 := by
          unfold indX; rw [ite_eq_right (fun hm => hr0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))]
        rw [Finset.prod_eq_zero (Finset.mem_univ r0) hz, zero_mul]
  simp_rw [hterm, Finset.sum_boole]
  -- Count valid injections by fibers over the first `h` entries `φ₁ : Fin h ↪ S0`!
  have hcount :
      ((Finset.univ : Finset (Fin (h + l) ↪ Fin N)).filter
        (fun φ => (∀ r : Fin h, φ ⟨r.val, by omega⟩ ∈ S0) ∧
                  (∀ s : Fin l, φ ⟨h + s.val, by omega⟩ ∈ S01))).card =
      i.descFactorial h * (k - h).descFactorial l := by
    let Valid := (Finset.univ : Finset (Fin (h + l) ↪ Fin N)).filter
      (fun φ => (∀ r : Fin h, φ ⟨r.val, by omega⟩ ∈ S0) ∧
                (∀ s : Fin l, φ ⟨h + s.val, by omega⟩ ∈ S01))
    let f1 (φ : Fin (h + l) ↪ Fin N) : Fin h ↪ Fin N :=
      ⟨fun r => φ ⟨r.val, by omega⟩, fun r₁ r₂ heq => Fin.ext (congrArg (fun x : Fin (h + l) => x.val) (φ.injective heq))⟩
    let Emb0 := (Finset.univ : Finset (Fin h ↪ Fin N)).filter (fun ψ => ∀ r, ψ r ∈ S0)
    have hEmb0_card : Emb0.card = i.descFactorial h := by
      have hbij : Emb0.card = Fintype.card (Fin h ↪ S0) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun ψ hψ => ⟨fun r => ⟨ψ r, (Finset.mem_filter.mp hψ).2 r⟩,
            fun r₁ r₂ heq => ψ.injective (congrArg Subtype.val heq)⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ψ₁ _ ψ₂ _ heq; ext r; exact congrArg (fun e : Fin h ↪ S0 => (e r).1.val) heq
        · intro e _
          refine ⟨⟨fun r => (e r).1, fun r₁ r₂ heq => e.injective (Subtype.ext heq)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => (e r).2⟩, ?_⟩
          ext r; rfl
      rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
    have hmaps : ∀ φ ∈ Valid, f1 φ ∈ Emb0 := fun φ hφ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.1⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ ψ ∈ Emb0, (Valid.filter (fun φ => f1 φ = ψ)).card = (k - h).descFactorial l := by
      intro ψ hψ
      have hψ_mem : ∀ r, ψ r ∈ S0 := (Finset.mem_filter.mp hψ).2
      let img := Finset.univ.image ψ
      have himg_sub : img ⊆ S01 := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hS0_sub (hψ_mem r)
      have himg_card : img.card = h := by
        rw [Finset.card_image_of_injective _ ψ.injective, Finset.card_univ, Fintype.card_fin]
      let Rem := S01 \ img
      have hRem_card : Rem.card = k - h := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, himg_card]
      have hbij : (Valid.filter (fun φ => f1 φ = ψ)).card = Fintype.card (Fin l ↪ Rem) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun φ hφ =>
          ⟨fun s => ⟨φ ⟨h + s.val, by omega⟩, by
            have hV := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2
            have hf := (Finset.mem_filter.mp hφ).2
            refine Finset.mem_sdiff.mpr ⟨hV.2 s, ?_⟩
            intro him; rcases Finset.mem_image.mp him with ⟨r, _, hr⟩
            have hfr : φ ⟨r.val, by omega⟩ = ψ r := congrArg (fun e : Fin h ↪ Fin N => e r) hf
            have heq := φ.injective (hfr.trans hr)
            have hv := congrArg Fin.val heq; simp only at hv; omega⟩,
           fun s₁ s₂ heq => Fin.ext (by
             have hv := congrArg Fin.val (φ.injective (congrArg Subtype.val heq)); simp only at hv; omega)⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro φ₁ hφ₁ φ₂ hφ₂ heq
          have hf1 := (Finset.mem_filter.mp hφ₁).2
          have hf2 := (Finset.mem_filter.mp hφ₂).2
          ext ⟨j, hj⟩
          by_cases hjh : j < h
          · have h1 : φ₁ ⟨j, hj⟩ = ψ ⟨j, hjh⟩ := congrArg (fun e : Fin h ↪ Fin N => e ⟨j, hjh⟩) hf1
            have h2 : φ₂ ⟨j, hj⟩ = ψ ⟨j, hjh⟩ := congrArg (fun e : Fin h ↪ Fin N => e ⟨j, hjh⟩) hf2
            exact congrArg Fin.val (h1.trans h2.symm)
          · have hs : j - h < l := by omega
            have h1 := congrArg (fun e : Fin l ↪ Rem => (e ⟨j - h, hs⟩).1.val) heq
            have ej : h + (j - h) = j := by omega
            have he1 : (⟨h + (j - h), by omega⟩ : Fin (h + l)) = ⟨j, hj⟩ := Fin.ext ej
            change (φ₁ ⟨h + (j - h), by omega⟩).val = (φ₂ ⟨h + (j - h), by omega⟩).val at h1
            rwa [he1] at h1
        · intro e _
          let fn : Fin (h + l) → Fin N := fun j =>
            if hj : j.val < h then ψ ⟨j.val, hj⟩ else (e ⟨j.val - h, by omega⟩).1
          have hinj : Function.Injective fn := by
            intro j₁ j₂ heq
            dsimp only [fn] at heq
            split_ifs at heq with h1 h2 h2
            · exact Fin.ext (congrArg (fun x : Fin h => x.val) (ψ.injective heq))
            · exfalso
              have hnot := (Finset.mem_sdiff.mp (e ⟨j₂.val - h, by omega⟩).2).2
              exact hnot (Finset.mem_image.mpr ⟨⟨j₁.val, h1⟩, Finset.mem_univ _, heq⟩)
            · exfalso
              have hnot := (Finset.mem_sdiff.mp (e ⟨j₁.val - h, by omega⟩).2).2
              exact hnot (Finset.mem_image.mpr ⟨⟨j₂.val, h2⟩, Finset.mem_univ _, heq.symm⟩)
            · have hv := congrArg (fun x : Fin l => x.val) (e.injective (Subtype.ext heq)); simp only at hv; exact Fin.ext (by omega)
          refine ⟨⟨fn, hinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
          · intro r; change fn ⟨r.val, by omega⟩ ∈ S0; dsimp only [fn]; rw [dite_eq_left r.isLt]; exact hψ_mem r
          · intro s; change fn ⟨h + s.val, by omega⟩ ∈ S01; dsimp only [fn]; rw [dite_eq_right (by simp)]
            exact (Finset.mem_sdiff.mp (e ⟨h + s.val - h, by omega⟩).2).1
          · ext r; change (fn ⟨r.val, by omega⟩).val = (ψ r).val; dsimp only [fn]; rw [dite_eq_left r.isLt]
          · ext s; change (fn ⟨h + s.val, by omega⟩).val = (e s).1.val; dsimp only [fn]; rw [dite_eq_right (by simp)]
            have : (⟨h + s.val - h, by omega⟩ : Fin l) = s := Fin.ext (by simp)
            rw [this]
      rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hRem_card]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, hEmb0_card, smul_eq_mul]
  rw [hcount]
  have hcast : ((i.descFactorial h * (k - h).descFactorial l : ℕ) : BivPoly) =
      Polynomial.C (Polynomial.C ((i.descFactorial h * (k - h).descFactorial l : ℕ) : ℚ)) := by simp
  rw [hcast, ← map_mul, ← map_mul]
  congr 2; ring

/-- Centered-indicator expansion of `bernsteinCoeffQ N (u^h v^l) i k`:
equals `∑_{a ≤ h, b ≤ l} C(h, a) C(l, b) u^{h - a} v^{l - b} * centAvg N a b ω`! -/
lemma monom_eq_sum_centAvg {N h l : ℕ} (hhl : h + l ≤ N) (ω : Fin N → Fin 3) :
    let i := (Finset.univ.filter (fun t => (ω t).val = 0)).card
    let k := (Finset.univ.filter (fun t => (ω t).val ≤ 1)).card
    Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) i k)) =
    ∑ a ∈ Finset.range (h + 1), ∑ b ∈ Finset.range (l + 1),
      Polynomial.C (Polynomial.C (((h.choose a * l.choose b : ℕ) : ℚ))) *
        sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - b)) * centAvg N a b ω := by
  intro i k
  rw [← rawAvg_eq_bernsteinCoeffQ hhl ω]
  -- Rewrite `indX = C X + centX` and `indY = X + centY`, then expand products over subsets `S ⊆ Fin h, T ⊆ Fin l`!
  have hX : ∀ c : Fin 3, indX c = centX c + Polynomial.C Polynomial.X := fun c => by unfold centX; ring
  have hY : ∀ c : Fin 3, indY c = centY c + Polynomial.X := fun c => by unfold centY; ring
  have hexp_φ : ∀ φ : Fin (h + l) ↪ Fin N,
      (∏ r : Fin h, indX (ω (φ ⟨r.val, by omega⟩))) *
      (∏ s : Fin l, indY (ω (φ ⟨h + s.val, by omega⟩))) =
      ∑ S : Finset (Fin h), ∑ T : Finset (Fin l),
        sepPoly (Polynomial.X ^ (h - S.card)) (Polynomial.X ^ (l - T.card)) *
          ((∏ r ∈ S, centX (ω (φ ⟨r.val, by omega⟩))) * (∏ s ∈ T, centY (ω (φ ⟨h + s.val, by omega⟩)))) := by
    intro φ
    simp_rw [hX, hY, Finset.prod_add, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const, Finset.prod_const]
    have hcS : (Finset.univ \ S).card = h - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hcT : (Finset.univ \ T).card = l - T.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hcS, hcT]
    have hsep : sepPoly (Polynomial.X ^ (h - S.card)) (Polynomial.X ^ (l - T.card)) =
        (Polynomial.C Polynomial.X : BivPoly) ^ (h - S.card) * (Polynomial.X : BivPoly) ^ (l - T.card) := by
      unfold sepPoly; simp
    rw [hsep]; ring
  simp_rw [hexp_φ]
  rw [Finset.sum_comm]
  have hcomm2 : ∀ S : Finset (Fin h),
      (∑ φ : Fin (h + l) ↪ Fin N, ∑ T : Finset (Fin l),
        sepPoly (Polynomial.X ^ (h - S.card)) (Polynomial.X ^ (l - T.card)) *
          ((∏ r ∈ S, centX (ω (φ ⟨r.val, by omega⟩))) * (∏ s ∈ T, centY (ω (φ ⟨h + s.val, by omega⟩))))) =
      ∑ T : Finset (Fin l), ∑ φ : Fin (h + l) ↪ Fin N,
        sepPoly (Polynomial.X ^ (h - S.card)) (Polynomial.X ^ (l - T.card)) *
          ((∏ r ∈ S, centX (ω (φ ⟨r.val, by omega⟩))) * (∏ s ∈ T, centY (ω (φ ⟨h + s.val, by omega⟩)))) :=
    fun _ => Finset.sum_comm
  simp_rw [hcomm2]
  rw [Finset.mul_sum]
  -- Group `S : Finset (Fin h)` by `a = S.card` and `T : Finset (Fin l)` by `b = T.card`!
  have hgroup : ∀ (S : Finset (Fin h)) (T : Finset (Fin l)),
      Polynomial.C (Polynomial.C (((N.descFactorial (h + l) : ℕ) : ℚ)⁻¹)) *
        ∑ φ : Fin (h + l) ↪ Fin N,
          sepPoly (Polynomial.X ^ (h - S.card)) (Polynomial.X ^ (l - T.card)) *
            ((∏ r ∈ S, centX (ω (φ ⟨r.val, by omega⟩))) * (∏ s ∈ T, centY (ω (φ ⟨h + s.val, by omega⟩)))) =
      sepPoly (Polynomial.X ^ (h - S.card)) (Polynomial.X ^ (l - T.card)) * centAvg N S.card T.card ω := by
    intro S T
    rw [← Finset.mul_sum]
    set a := S.card; set b := T.card
    have ha_le : a ≤ h := le_trans (Finset.card_le_univ S) (by simp)
    have hb_le : b ≤ l := le_trans (Finset.card_le_univ T) (by simp)
    let eS := S.orderIsoOfFin rfl
    let eT := T.orderIsoOfFin rfl
    let res (φ : Fin (h + l) ↪ Fin N) : Fin (a + b) ↪ Fin N :=
      ⟨fun j => if hj : j.val < a then φ ⟨(eS ⟨j.val, hj⟩).1.val, by omega⟩
                else φ ⟨h + (eT ⟨j.val - a, by omega⟩).1.val, by omega⟩, by
        intro j₁ j₂ heq
        dsimp only at heq
        split_ifs at heq with h1 h2 h2
        · have hv := congrArg (fun x : Fin (h + l) => x.val) (φ.injective heq); simp only at hv
          have he := eS.injective (Subtype.ext (Fin.ext hv))
          exact Fin.ext (congrArg (fun x : Fin a => x.val) he)
        · exfalso; have hv := congrArg (fun x : Fin (h + l) => x.val) (φ.injective heq); simp only at hv
          have hlt := (eS ⟨j₁.val, h1⟩).1.isLt; omega
        · exfalso; have hv := congrArg (fun x : Fin (h + l) => x.val) (φ.injective heq); simp only at hv
          have hlt := (eS ⟨j₂.val, h2⟩).1.isLt; omega
        · have hsub := congrArg (fun x : Fin (h + l) => x.val) (φ.injective heq); simp only at hsub
          have hsub2 : (eT ⟨j₁.val - a, by omega⟩).1.val = (eT ⟨j₂.val - a, by omega⟩).1.val := by omega
          have he := eT.injective (Subtype.ext (Fin.ext hsub2))
          have hv := congrArg (fun x : Fin b => x.val) he; dsimp only at hv; exact Fin.ext (by omega)⟩
    have hres_lt : ∀ (φ : Fin (h + l) ↪ Fin N) (j : Fin (a + b)) (hj : j.val < a),
        res φ j = φ ⟨(eS ⟨j.val, hj⟩).1.val, by omega⟩ := fun φ j hj => by
      change (if hj' : j.val < a then _ else _) = _; rw [dite_eq_left hj]
    have hres_ge : ∀ (φ : Fin (h + l) ↪ Fin N) (j : Fin (a + b)) (hj : ¬ j.val < a),
        res φ j = φ ⟨h + (eT ⟨j.val - a, by omega⟩).1.val, by omega⟩ := fun φ j hj => by
      change (if hj' : j.val < a then _ else _) = _; rw [dite_eq_right hj]
    -- Every `φ` has its product equal to the product for `res φ`, and each fiber of `res` has size `(N - (a + b))_{(h + l) - (a + b)}`!
    have hprod_res : ∀ φ : Fin (h + l) ↪ Fin N,
        (∏ r ∈ S, centX (ω (φ ⟨r.val, by omega⟩))) * (∏ s ∈ T, centY (ω (φ ⟨h + s.val, by omega⟩))) =
        (∏ r : Fin a, centX (ω (res φ ⟨r.val, by omega⟩))) *
        (∏ s : Fin b, centY (ω (res φ ⟨a + s.val, by omega⟩))) := by
      intro φ
      congr 1
      · refine Finset.prod_bij (fun r hr => eS.symm ⟨r, hr⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro r₁ hr₁ r₂ hr₂ heq; exact congrArg Subtype.val (eS.symm.injective heq)
        · intro j _; exact ⟨(eS j).1, (eS j).2, eS.symm_apply_apply j⟩
        · intro r hr
          rw [hres_lt φ ⟨(eS.symm ⟨r, hr⟩).val, by omega⟩ (eS.symm ⟨r, hr⟩).isLt]
          have h1 : eS ⟨(eS.symm ⟨r, hr⟩).val, (eS.symm ⟨r, hr⟩).isLt⟩ = ⟨r, hr⟩ := eS.apply_symm_apply ⟨r, hr⟩
          exact congrArg (fun x => centX (ω (φ x))) (Fin.ext (congrArg (fun y : S => y.1.val) h1.symm))
      · refine Finset.prod_bij (fun s hs => eT.symm ⟨s, hs⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro s₁ hs₁ s₂ hs₂ heq; exact congrArg Subtype.val (eT.symm.injective heq)
        · intro j _; exact ⟨(eT j).1, (eT j).2, eT.symm_apply_apply j⟩
        · intro s hs
          rw [hres_ge φ ⟨a + (eT.symm ⟨s, hs⟩).val, by omega⟩ (by dsimp only; omega)]
          have hidx : (⟨a + (eT.symm ⟨s, hs⟩).val - a, by omega⟩ : Fin b) = eT.symm ⟨s, hs⟩ := Fin.ext (by dsimp only; omega)
          have h1 : eT ⟨a + (eT.symm ⟨s, hs⟩).val - a, by omega⟩ = ⟨s, hs⟩ := by rw [hidx, eT.apply_symm_apply]
          exact congrArg (fun x => centY (ω (φ x))) (Fin.ext (by dsimp only; rw [congrArg (fun y : T => y.1.val) h1]))
    simp_rw [hprod_res]
    rw [← Finset.sum_fiberwise_of_maps_to (g := res) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib_card : ∀ ψ : Fin (a + b) ↪ Fin N,
        ((Finset.univ : Finset (Fin (h + l) ↪ Fin N)).filter (fun φ => res φ = ψ)).card =
        (N - (a + b)).descFactorial ((h + l) - (a + b)) := by
      intro ψ
      let Dom : Finset (Fin (h + l)) :=
        S.image (fun r => ⟨r.val, by omega⟩) ∪ T.image (fun s => ⟨h + s.val, by omega⟩)
      have hDom_disj : Disjoint (S.image (fun r : Fin h => (⟨r.val, by omega⟩ : Fin (h + l))))
          (T.image (fun s : Fin l => (⟨h + s.val, by omega⟩ : Fin (h + l)))) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
        have hv := congrArg (fun x : Fin (h + l) => x.val) heq; simp only at hv; omega
      have hDom_card : Dom.card = a + b := by
        dsimp only [Dom]
        rw [Finset.card_union_of_disjoint hDom_disj,
            Finset.card_image_of_injective S (fun _ _ heq => Fin.ext (congrArg (fun x : Fin (h + l) => x.val) heq)),
            Finset.card_image_of_injective T (fun _ _ heq => Fin.ext (by have hv := congrArg (fun x : Fin (h + l) => x.val) heq; simp only at hv; omega))]
      let CompDom := Finset.univ \ Dom
      have hCD_card : CompDom.card = (h + l) - (a + b) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hDom_card]
      let CompRan := Finset.univ \ Finset.univ.image ψ
      have hCR_card : CompRan.card = N - (a + b) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injective _ ψ.injective, Finset.card_univ, Fintype.card_fin]
      -- Bijection between `{φ | res φ = ψ}` and `CompDom ↪ CompRan`!
      have hbij : ((Finset.univ : Finset (Fin (h + l) ↪ Fin N)).filter (fun φ => res φ = ψ)).card =
          Fintype.card (CompDom ↪ CompRan) := by
        rw [← Finset.card_univ]
        -- Helper: every `j ∈ Dom` has a unique `idx j : Fin (a + b)` such that `φ j = res φ (idx j)`.
        have hDom_eq : ∀ (φ : Fin (h + l) ↪ Fin N), res φ = ψ →
            ∀ j : Fin (h + l), j ∈ Dom → ∃ k : Fin (a + b), φ j = ψ k := by
          intro φ hres j hj
          rcases Finset.mem_union.mp hj with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨r, hr, rfl⟩
            refine ⟨⟨(eS.symm ⟨r, hr⟩).val, by omega⟩, ?_⟩
            rw [← hres, hres_lt φ ⟨(eS.symm ⟨r, hr⟩).val, by omega⟩ (eS.symm ⟨r, hr⟩).isLt]
            have h1' : eS ⟨(eS.symm ⟨r, hr⟩).val, (eS.symm ⟨r, hr⟩).isLt⟩ = ⟨r, hr⟩ := eS.apply_symm_apply ⟨r, hr⟩
            exact congrArg φ (Fin.ext (congrArg (fun y : S => y.1.val) h1'.symm))
          · rcases Finset.mem_image.mp h2 with ⟨s, hs, rfl⟩
            refine ⟨⟨a + (eT.symm ⟨s, hs⟩).val, by omega⟩, ?_⟩
            rw [← hres, hres_ge φ ⟨a + (eT.symm ⟨s, hs⟩).val, by omega⟩ (by dsimp only; omega)]
            have hidx : (⟨a + (eT.symm ⟨s, hs⟩).val - a, by omega⟩ : Fin b) = eT.symm ⟨s, hs⟩ := Fin.ext (by dsimp only; omega)
            have h1' : eT ⟨a + (eT.symm ⟨s, hs⟩).val - a, by omega⟩ = ⟨s, hs⟩ := by rw [hidx, eT.apply_symm_apply]
            exact congrArg φ (Fin.ext (by dsimp only; rw [congrArg (fun y : T => y.1.val) h1']))
        have hIm_eq : ∀ (φ : Fin (h + l) ↪ Fin N), res φ = ψ →
            ∀ k : Fin (a + b), ∃ j ∈ Dom, φ j = ψ k := by
          intro φ hres k
          by_cases hk : k.val < a
          · refine ⟨⟨(eS ⟨k.val, hk⟩).1.val, by omega⟩,
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(eS ⟨k.val, hk⟩).1, (eS ⟨k.val, hk⟩).2, rfl⟩), ?_⟩
            rw [← hres, hres_lt φ k hk]
          · refine ⟨⟨h + (eT ⟨k.val - a, by omega⟩).1.val, by omega⟩,
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(eT ⟨k.val - a, by omega⟩).1, (eT ⟨k.val - a, by omega⟩).2, rfl⟩), ?_⟩
            rw [← hres, hres_ge φ k hk]
        refine Finset.card_bij (fun φ hφ =>
          ⟨fun j => ⟨φ j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun him => by
            rcases Finset.mem_image.mp him with ⟨k, _, hk⟩
            rcases hIm_eq φ (Finset.mem_filter.mp hφ).2 k with ⟨j', hj', hφj'⟩
            have heq := φ.injective (hφj'.trans hk)
            exact (Finset.mem_sdiff.mp j.2).2 (heq ▸ hj')⟩⟩,
           fun j₁ j₂ heq => Subtype.ext (φ.injective (congrArg Subtype.val heq))⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro φ₁ hφ₁ φ₂ hφ₂ heq
          have hr1 := (Finset.mem_filter.mp hφ₁).2
          have hr2 := (Finset.mem_filter.mp hφ₂).2
          ext j
          by_cases hj : j ∈ Dom
          · rcases Finset.mem_union.mp hj with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨r, hr, rfl⟩
              have hval : ∀ φ : Fin (h + l) ↪ Fin N, res φ = ψ →
                  φ ⟨r.val, by omega⟩ = ψ ⟨(eS.symm ⟨r, hr⟩).val, by omega⟩ := by
                intro φ hres; rw [← hres, hres_lt φ ⟨(eS.symm ⟨r, hr⟩).val, by omega⟩ (eS.symm ⟨r, hr⟩).isLt]
                have h1' : eS ⟨(eS.symm ⟨r, hr⟩).val, (eS.symm ⟨r, hr⟩).isLt⟩ = ⟨r, hr⟩ := eS.apply_symm_apply ⟨r, hr⟩
                exact congrArg φ (Fin.ext (congrArg (fun y : S => y.1.val) h1'.symm))
              rw [hval φ₁ hr1, hval φ₂ hr2]
            · rcases Finset.mem_image.mp h2 with ⟨s, hs, rfl⟩
              have hval : ∀ φ : Fin (h + l) ↪ Fin N, res φ = ψ →
                  φ ⟨h + s.val, by omega⟩ = ψ ⟨a + (eT.symm ⟨s, hs⟩).val, by omega⟩ := by
                intro φ hres; rw [← hres, hres_ge φ ⟨a + (eT.symm ⟨s, hs⟩).val, by omega⟩ (by dsimp only; omega)]
                have hidx : (⟨a + (eT.symm ⟨s, hs⟩).val - a, by omega⟩ : Fin b) = eT.symm ⟨s, hs⟩ := Fin.ext (by dsimp only; omega)
                have h1' : eT ⟨a + (eT.symm ⟨s, hs⟩).val - a, by omega⟩ = ⟨s, hs⟩ := by rw [hidx, eT.apply_symm_apply]
                exact congrArg φ (Fin.ext (by dsimp only; rw [congrArg (fun y : T => y.1.val) h1']))
              rw [hval φ₁ hr1, hval φ₂ hr2]
          · exact congrArg (fun e : CompDom ↪ CompRan => (e ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).1.val) heq
        · intro e _
          let fn : Fin (h + l) → Fin N := fun j =>
            if hj : j ∈ Dom then
              if hlt : j.val < h then
                have hrS : (⟨j.val, hlt⟩ : Fin h) ∈ S := by
                  rcases Finset.mem_union.mp hj with h1 | h2
                  · rcases Finset.mem_image.mp h1 with ⟨r, hr, heq⟩
                    have hv := congrArg (fun x : Fin (h + l) => x.val) heq; simp only at hv
                    have : r = ⟨j.val, hlt⟩ := Fin.ext hv; exact this ▸ hr
                  · exfalso; rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
                    have hv := congrArg (fun x : Fin (h + l) => x.val) heq; simp only at hv; omega
                ψ ⟨(eS.symm ⟨⟨j.val, hlt⟩, hrS⟩).val, by omega⟩
              else
                have hsT : (⟨j.val - h, by omega⟩ : Fin l) ∈ T := by
                  rcases Finset.mem_union.mp hj with h1 | h2
                  · exfalso; rcases Finset.mem_image.mp h1 with ⟨r, _, heq⟩
                    have hv := congrArg (fun x : Fin (h + l) => x.val) heq; simp only at hv; omega
                  · rcases Finset.mem_image.mp h2 with ⟨s, hs, heq⟩
                    have hv := congrArg (fun x : Fin (h + l) => x.val) heq; simp only at hv
                    have : s = ⟨j.val - h, by omega⟩ := Fin.ext (by simp only; omega)
                    exact this ▸ hs
                ψ ⟨a + (eT.symm ⟨⟨j.val - h, by omega⟩, hsT⟩).val, by omega⟩
            else (e ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).1
          have hinj : Function.Injective fn := by
            have hfin : ∀ (u : Fin S.card) (v : Fin T.card), u.val ≠ a + v.val := fun u v h => by
              have := u.isLt; omega
            have hT_eq : ∀ (u v : Fin T.card), a + u.val = a + v.val → u = v := fun u v h => Fin.ext (by omega)
            intro j₁ j₂ heq
            dsimp only [fn] at heq
            split_ifs at heq with hj1 hlt1 hj2 hlt2 hj2 hlt2
            · have hv := congrArg (fun x : Fin (a + b) => x.val) (ψ.injective heq); simp only at hv
              have he := eS.symm.injective (Fin.ext hv)
              exact Fin.ext (congrArg (fun x : S => x.1.val) he)
            · exfalso; have hv := congrArg (fun x : Fin (a + b) => x.val) (ψ.injective heq); simp only at hv
              exact hfin _ _ hv
            · exfalso
              exact (Finset.mem_sdiff.mp (e ⟨j₂, _⟩).2).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq⟩)
            · exfalso; have hv := congrArg (fun x : Fin (a + b) => x.val) (ψ.injective heq); simp only at hv
              exact hfin _ _ hv.symm
            · have hv := congrArg (fun x : Fin (a + b) => x.val) (ψ.injective heq); simp only at hv
              have he := eT.symm.injective (hT_eq _ _ hv)
              have hval := congrArg (fun x : T => x.1.val) he; dsimp only at hval; exact Fin.ext (by omega)
            · exfalso
              exact (Finset.mem_sdiff.mp (e ⟨j₂, _⟩).2).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq⟩)
            · exfalso
              exact (Finset.mem_sdiff.mp (e ⟨j₁, _⟩).2).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq.symm⟩)
            · exfalso
              exact (Finset.mem_sdiff.mp (e ⟨j₁, _⟩).2).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq.symm⟩)
            · exact congrArg Subtype.val (e.injective (Subtype.ext heq))
          refine ⟨⟨fn, hinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · ext k
            change (if hk : k.val < a then fn ⟨(eS ⟨k.val, hk⟩).1.val, by omega⟩
                    else fn ⟨h + (eT ⟨k.val - a, by omega⟩).1.val, by omega⟩).val = (ψ k).val
            split_ifs with hk
            · dsimp only [fn]
              have hmem : (⟨(eS ⟨k.val, hk⟩).1.val, by omega⟩ : Fin (h + l)) ∈ Dom :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(eS ⟨k.val, hk⟩).1, (eS ⟨k.val, hk⟩).2, rfl⟩)
              rw [dite_eq_left hmem, dite_eq_left (eS ⟨k.val, hk⟩).1.isLt]
              congr 1; congr 1; apply Fin.ext; dsimp only
              have : (⟨⟨(eS ⟨k.val, hk⟩).1.val, (eS ⟨k.val, hk⟩).1.isLt⟩, _⟩ : S) = eS ⟨k.val, hk⟩ := rfl
              rw [this, eS.symm_apply_apply]
            · dsimp only [fn]
              have hmem : (⟨h + (eT ⟨k.val - a, by omega⟩).1.val, by omega⟩ : Fin (h + l)) ∈ Dom :=
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(eT ⟨k.val - a, by omega⟩).1, (eT ⟨k.val - a, by omega⟩).2, rfl⟩)
              rw [dite_eq_left hmem, dite_eq_right (by simp)]
              congr 1; congr 1; apply Fin.ext; dsimp only
              have hsub : ∀ (hT : (⟨h + (eT ⟨k.val - a, by omega⟩).1.val - h, by omega⟩ : Fin l) ∈ T),
                  (⟨⟨h + (eT ⟨k.val - a, by omega⟩).1.val - h, by omega⟩, hT⟩ : T) = eT ⟨k.val - a, by omega⟩ :=
                fun _ => Subtype.ext (Fin.ext (by simp))
              rw [hsub _, eT.symm_apply_apply]; dsimp only; omega
          · ext j; change (fn j.1).val = (e j).1.val; dsimp only [fn]; rw [dite_eq_right (Finset.mem_sdiff.mp j.2).2]
      rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hCD_card, hCR_card]
    have hsum_fib : ∀ ψ : Fin (a + b) ↪ Fin N,
        (∑ _φ ∈ (Finset.univ : Finset (Fin (h + l) ↪ Fin N)).filter (fun φ => res φ = ψ),
          (∏ r : Fin a, centX (ω (ψ ⟨r.val, by omega⟩))) *
          (∏ s : Fin b, centY (ω (ψ ⟨a + s.val, by omega⟩)))) =
        (((N - (a + b)).descFactorial ((h + l) - (a + b)) : ℕ) : BivPoly) *
          ((∏ r : Fin a, centX (ω (ψ ⟨r.val, by omega⟩))) *
           (∏ s : Fin b, centY (ω (ψ ⟨a + s.val, by omega⟩)))) := by
      intro ψ
      rw [Finset.sum_const, hfib_card ψ, nsmul_eq_mul]
    have hcongr : ∀ ψ ∈ (Finset.univ : Finset (Fin (a + b) ↪ Fin N)),
        (∑ φ ∈ (Finset.univ : Finset (Fin (h + l) ↪ Fin N)).filter (fun φ => res φ = ψ),
          (∏ r : Fin a, centX (ω (res φ ⟨r.val, by omega⟩))) *
          (∏ s : Fin b, centY (ω (res φ ⟨a + s.val, by omega⟩)))) =
        (((N - (a + b)).descFactorial ((h + l) - (a + b)) : ℕ) : BivPoly) *
          ((∏ r : Fin a, centX (ω (ψ ⟨r.val, by omega⟩))) *
           (∏ s : Fin b, centY (ω (ψ ⟨a + s.val, by omega⟩)))) := by
      intro ψ _
      rw [← hsum_fib ψ]
      refine Finset.sum_congr rfl fun φ hφ => ?_
      rw [(Finset.mem_filter.mp hφ).2]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    unfold centAvg
    have hdesc : N.descFactorial (h + l) =
        N.descFactorial (a + b) * (N - (a + b)).descFactorial ((h + l) - (a + b)) := by
      have hfpos : 0 < (N - (h + l)).factorial := Nat.factorial_pos _
      apply Nat.eq_of_mul_eq_mul_right hfpos
      have h1 := descFactorial_mul_factorial_sub hhl
      have h2 := descFactorial_mul_factorial_sub (show a + b ≤ N by omega)
      have h3 := descFactorial_mul_factorial_sub (show (h + l) - (a + b) ≤ N - (a + b) by omega)
      rw [show N - (a + b) - (h + l - (a + b)) = N - (h + l) by omega] at h3
      rw [h1, mul_assoc, h3, h2]
    have hne1 : ((N.descFactorial (a + b) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
    have hne2 : (((N - (a + b)).descFactorial ((h + l) - (a + b)) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
    have hrat : (((N.descFactorial (h + l) : ℕ) : ℚ)⁻¹) *
        (((N - (a + b)).descFactorial ((h + l) - (a + b)) : ℕ) : ℚ) =
        ((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹ := by
      rw [hdesc, Nat.cast_mul]; field_simp [hne1, hne2]
    have hcast : (((N - (a + b)).descFactorial ((h + l) - (a + b)) : ℕ) : BivPoly) =
        Polynomial.C (Polynomial.C (((N - (a + b)).descFactorial ((h + l) - (a + b)) : ℕ) : ℚ)) := by simp
    rw [hcast]
    calc Polynomial.C (Polynomial.C (((N.descFactorial (h + l) : ℕ) : ℚ)⁻¹)) *
          (sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - b)) *
            (Polynomial.C (Polynomial.C (((N - (a + b)).descFactorial ((h + l) - (a + b)) : ℕ) : ℚ)) *
              ∑ ψ : Fin (a + b) ↪ Fin N,
                (∏ r : Fin a, centX (ω (ψ ⟨r.val, by omega⟩))) *
                (∏ s : Fin b, centY (ω (ψ ⟨a + s.val, by omega⟩)))))
        = sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - b)) *
            (Polynomial.C (Polynomial.C ((((N.descFactorial (h + l) : ℕ) : ℚ)⁻¹) *
              (((N - (a + b)).descFactorial ((h + l) - (a + b)) : ℕ) : ℚ))) *
              ∑ ψ : Fin (a + b) ↪ Fin N,
                (∏ r : Fin a, centX (ω (ψ ⟨r.val, by omega⟩))) *
                (∏ s : Fin b, centY (ω (ψ ⟨a + s.val, by omega⟩)))) := by rw [map_mul, map_mul]; ring
      _ = _ := by rw [hrat]
  -- Now sum `hgroup` over `S` and `T`, grouping by `S.card = a` and `T.card = b`!
  have hsum_ST :
      (∑ S : Finset (Fin h),
        Polynomial.C (Polynomial.C (((N.descFactorial (h + l) : ℕ) : ℚ)⁻¹)) *
        ∑ T : Finset (Fin l), ∑ φ : Fin (h + l) ↪ Fin N,
          sepPoly (Polynomial.X ^ (h - S.card)) (Polynomial.X ^ (l - T.card)) *
            ((∏ r ∈ S, centX (ω (φ ⟨r.val, by omega⟩))) * (∏ s ∈ T, centY (ω (φ ⟨h + s.val, by omega⟩))))) =
      ∑ S : Finset (Fin h), ∑ T : Finset (Fin l),
        sepPoly (Polynomial.X ^ (h - S.card)) (Polynomial.X ^ (l - T.card)) * centAvg N S.card T.card ω := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => hgroup S T
  rw [hsum_ST]
  have hS : ∀ f : ℕ → BivPoly,
      (∑ S : Finset (Fin h), f S.card) =
      ∑ a ∈ Finset.range (h + 1), Polynomial.C (Polynomial.C ((h.choose a : ℕ) : ℚ)) * f a := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (h + 1))
        (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ S) (by simp))))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun S => S.card = a), f S.card = f a :=
      fun S hS => by rw [(Finset.mem_filter.mp hS).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Finset (Fin h))).filter (fun S => S.card = a)).card = h.choose a := by
      have : (Finset.univ : Finset (Finset (Fin h))).filter (fun S => S.card = a) = Finset.univ.powersetCard a := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]; simp
  have hT : ∀ f : ℕ → BivPoly,
      (∑ T : Finset (Fin l), f T.card) =
      ∑ b ∈ Finset.range (l + 1), Polynomial.C (Polynomial.C ((l.choose b : ℕ) : ℚ)) * f b := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (l + 1))
        (fun T _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ T) (by simp))))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : ∀ T ∈ (Finset.univ : Finset (Finset (Fin l))).filter (fun T => T.card = b), f T.card = f b :=
      fun T hT => by rw [(Finset.mem_filter.mp hT).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Finset (Fin l))).filter (fun T => T.card = b)).card = l.choose b := by
      have : (Finset.univ : Finset (Finset (Fin l))).filter (fun T => T.card = b) = Finset.univ.powersetCard b := by
        ext T; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]; simp
  rw [hS (fun a => ∑ T : Finset (Fin l), sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - T.card)) * centAvg N a T.card ω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hT (fun b => sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - b)) * centAvg N a b ω), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.cast_mul, map_mul, map_mul]; ring

/-- Centered-indicator expansion for ANY separable polynomial `sepPoly f g` (`deg f + deg g ≤ N`)! -/
lemma sepPoly_eq_sum_centAvg {N : ℕ} {f g : Polynomial ℚ}
    (hdeg : f.natDegree + g.natDegree ≤ N) (ω : Fin N → Fin 3) :
    let i := (Finset.univ.filter (fun t => (ω t).val = 0)).card
    let k := (Finset.univ.filter (fun t => (ω t).val ≤ 1)).card
    Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly f g) i k)) =
    ∑ a ∈ Finset.range (f.natDegree + 1), ∑ b ∈ Finset.range (g.natDegree + 1),
      Polynomial.C (Polynomial.C (((a.factorial * b.factorial : ℕ) : ℚ)⁻¹)) *
        sepPoly (Polynomial.derivative^[a] f) (Polynomial.derivative^[b] g) * centAvg N a b ω := by
  intro i k
  -- Expand `f` and `g` as sums of monomials and use `iterate_derivative_X_pow_eq_C_mul`!
  have hfg : sepPoly f g =
      ∑ h ∈ Finset.range (f.natDegree + 1), ∑ l ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (Polynomial.C (f.coeff h * g.coeff l)) * sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l) := by
    apply bivPoly_ext; intro u v
    rw [bivCoeff_sepPoly, bivCoeff_sum]
    have h1 : ∀ h ∈ Finset.range (f.natDegree + 1),
        bivCoeff (∑ l ∈ Finset.range (g.natDegree + 1),
          Polynomial.C (Polynomial.C (f.coeff h * g.coeff l)) * sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) u v =
        if u = h ∧ v < g.natDegree + 1 then f.coeff h * g.coeff v else 0 := by
      intro h _; rw [bivCoeff_sum]
      have h2 : ∀ l ∈ Finset.range (g.natDegree + 1),
          bivCoeff (Polynomial.C (Polynomial.C (f.coeff h * g.coeff l)) * sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) u v =
          if u = h ∧ v = l then f.coeff h * g.coeff l else 0 := by
        intro l _; rw [bivCoeff_smul, bivCoeff_monom]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h2]
      by_cases hu : u = h
      · by_cases hv : v < g.natDegree + 1
        · rw [ite_eq_left ⟨hu, hv⟩, Finset.sum_eq_single v]
          · simp [hu]
          · intro l _ hlv; rw [ite_eq_right (fun hm => hlv hm.2.symm)]
          · intro hnot; exact absurd (Finset.mem_range.mpr hv) hnot
        · rw [ite_eq_right (fun hm => hv hm.2)]
          apply Finset.sum_eq_zero; intro l hl
          have hlt := Finset.mem_range.mp hl; rw [ite_eq_right (fun hm : u = h ∧ v = l => hv (hm.2 ▸ hlt))]
      · rw [ite_eq_right (fun hm => hu hm.1)]
        apply Finset.sum_eq_zero; intro l _; rw [ite_eq_right (fun hm => hu hm.1)]
    rw [Finset.sum_congr rfl h1]
    by_cases hu : u < f.natDegree + 1
    · rw [Finset.sum_eq_single u]
      · by_cases hv : v < g.natDegree + 1
        · rw [ite_eq_left ⟨rfl, hv⟩]
        · rw [ite_eq_right (fun hm => hv hm.2), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < v), mul_zero]
      · intro h _ hhu; rw [ite_eq_right (fun hm => hhu hm.1.symm)]
      · intro hnot; exact absurd (Finset.mem_range.mpr hu) hnot
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < u), zero_mul]
      · intro h hh; have hlt := Finset.mem_range.mp hh; rw [ite_eq_right (fun hm : u = h ∧ v < g.natDegree + 1 => hu (hm.1 ▸ hlt))]
  conv_lhs => rw [hfg]
  simp_rw [bernsteinCoeffQ_sum, bernsteinCoeffQ_smul, map_sum]
  have hmulC : ∀ (c d : ℚ), Polynomial.C (Polynomial.C (c * d)) = Polynomial.C (Polynomial.C c) * Polynomial.C (Polynomial.C d) :=
    fun c d => by rw [map_mul, map_mul]
  simp_rw [hmulC]
  have hsub : ∀ h ∈ Finset.range (f.natDegree + 1), ∀ l ∈ Finset.range (g.natDegree + 1),
      Polynomial.C (Polynomial.C (f.coeff h * g.coeff l)) *
        Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) i k)) =
      ∑ a ∈ Finset.range (f.natDegree + 1), ∑ b ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (Polynomial.C (f.coeff h * g.coeff l * ((h.choose a * l.choose b : ℕ) : ℚ))) *
          sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - b)) * centAvg N a b ω := by
    intro h hh l hl
    have hh' : h ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hl' : l ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [monom_eq_sum_centAvg (by omega) ω, Finset.mul_sum]
    have h1 : ∀ a ∈ Finset.range (h + 1),
        Polynomial.C (Polynomial.C (f.coeff h * g.coeff l)) *
          (∑ b ∈ Finset.range (l + 1),
            Polynomial.C (Polynomial.C (((h.choose a * l.choose b : ℕ) : ℚ))) *
              sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - b)) * centAvg N a b ω) =
        ∑ b ∈ Finset.range (g.natDegree + 1),
          Polynomial.C (Polynomial.C (f.coeff h * g.coeff l * ((h.choose a * l.choose b : ℕ) : ℚ))) *
            sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - b)) * centAvg N a b ω := by
      intro a _
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : l + 1 ≤ g.natDegree + 1))]
      · refine Finset.sum_congr rfl fun b _ => ?_; rw [map_mul, map_mul]; ring
      · intro b _ hb
        have hlt : l < b := by simp only [Finset.mem_range] at hb; omega
        rw [Nat.choose_eq_zero_of_lt hlt]; simp
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_subset (Finset.range_mono (by omega : h + 1 ≤ f.natDegree + 1)) ?_
    intro a _ ha
    have hlt : h < a := by simp only [Finset.mem_range] at ha; omega
    apply Finset.sum_eq_zero; intro b _
    rw [Nat.choose_eq_zero_of_lt hlt]; simp
  have hrew :
      (∑ h ∈ Finset.range (f.natDegree + 1), ∑ l ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (Polynomial.C (f.coeff h)) * Polynomial.C (Polynomial.C (g.coeff l)) *
          Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l)) i k))) =
      ∑ h ∈ Finset.range (f.natDegree + 1), ∑ l ∈ Finset.range (g.natDegree + 1),
        ∑ a ∈ Finset.range (f.natDegree + 1), ∑ b ∈ Finset.range (g.natDegree + 1),
          Polynomial.C (Polynomial.C (f.coeff h * g.coeff l * ((h.choose a * l.choose b : ℕ) : ℚ))) *
            sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - b)) * centAvg N a b ω := by
    refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun l hl => ?_
    rw [← hmulC]; exact hsub h hh l hl
  rw [hrew]
  -- Swap `(h, l)` and `(a, b)` sums, then recognize `f^{(a)} / a!` and `g^{(b)} / b!`!
  have hswap4 : ∀ F : ℕ → ℕ → ℕ → ℕ → BivPoly,
      (∑ h ∈ Finset.range (f.natDegree + 1), ∑ l ∈ Finset.range (g.natDegree + 1),
        ∑ a ∈ Finset.range (f.natDegree + 1), ∑ b ∈ Finset.range (g.natDegree + 1), F h l a b) =
      ∑ a ∈ Finset.range (f.natDegree + 1), ∑ b ∈ Finset.range (g.natDegree + 1),
        ∑ h ∈ Finset.range (f.natDegree + 1), ∑ l ∈ Finset.range (g.natDegree + 1), F h l a b := by
    intro F
    have h1 : ∀ h ∈ Finset.range (f.natDegree + 1),
        (∑ l ∈ Finset.range (g.natDegree + 1), ∑ a ∈ Finset.range (f.natDegree + 1), ∑ b ∈ Finset.range (g.natDegree + 1), F h l a b) =
        ∑ a ∈ Finset.range (f.natDegree + 1), ∑ l ∈ Finset.range (g.natDegree + 1), ∑ b ∈ Finset.range (g.natDegree + 1), F h l a b :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : ∀ h ∈ Finset.range (f.natDegree + 1),
        (∑ l ∈ Finset.range (g.natDegree + 1), ∑ b ∈ Finset.range (g.natDegree + 1), F h l a b) =
        ∑ b ∈ Finset.range (g.natDegree + 1), ∑ l ∈ Finset.range (g.natDegree + 1), F h l a b :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  rw [hswap4]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  have hderiv_id : ∀ (P : Polynomial ℚ) (m : ℕ),
      Polynomial.C ((m.factorial : ℕ) : ℚ)⁻¹ * Polynomial.derivative^[m] P =
      ∑ d ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff d * ((d.choose m : ℕ) : ℚ)) * Polynomial.X ^ (d - m) := by
    intro P m
    ext r
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, Polynomial.finsetSum_coeff]
    have hterm : ∀ d ∈ Finset.range (P.natDegree + 1),
        (Polynomial.C (P.coeff d * ((d.choose m : ℕ) : ℚ)) * Polynomial.X ^ (d - m)).coeff r =
        if d = r + m then P.coeff d * ((d.choose m : ℕ) : ℚ) else 0 := by
      intro d _
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hd : m ≤ d
      · by_cases h1 : r = d - m
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
        split_ifs <;> rfl
    rw [Finset.sum_congr rfl hterm]
    by_cases hrm : r + m < P.natDegree + 1
    · rw [Finset.sum_eq_single (r + m)]
      · rw [ite_eq_left rfl]
        have hdesc : ((r + m).descFactorial m : ℕ) = (r + m).choose m * m.factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
        have hne : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hrat : (((r + m).descFactorial m : ℕ) : ℚ) = (((r + m).choose m : ℕ) : ℚ) * ((m.factorial : ℕ) : ℚ) := by
          exact_mod_cast hdesc
        rw [nsmul_eq_mul, hrat]; field_simp [hne]
      · intro d _ hd; rw [ite_eq_right hd]
      · intro hnot; exact absurd (Finset.mem_range.mpr hrm) hnot
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; ring
      · intro d hd; have hlt := Finset.mem_range.mp hd; rw [ite_eq_right (by omega)]
  have hprod_deriv :
      Polynomial.C (Polynomial.C (((a.factorial * b.factorial : ℕ) : ℚ)⁻¹)) *
        sepPoly (Polynomial.derivative^[a] f) (Polynomial.derivative^[b] g) =
      ∑ h ∈ Finset.range (f.natDegree + 1), ∑ l ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (Polynomial.C (f.coeff h * g.coeff l * ((h.choose a * l.choose b : ℕ) : ℚ))) *
          sepPoly (Polynomial.X ^ (h - a)) (Polynomial.X ^ (l - b)) := by
    have hsep : Polynomial.C (Polynomial.C (((a.factorial * b.factorial : ℕ) : ℚ)⁻¹)) *
        sepPoly (Polynomial.derivative^[a] f) (Polynomial.derivative^[b] g) =
        sepPoly (Polynomial.C ((a.factorial : ℕ) : ℚ)⁻¹ * Polynomial.derivative^[a] f)
                (Polynomial.C ((b.factorial : ℕ) : ℚ)⁻¹ * Polynomial.derivative^[b] g) := by
      rw [sepPoly_smul_left, sepPoly_smul_right, ← mul_assoc, ← map_mul, ← map_mul]
      congr 3; push_cast; rw [mul_inv]
    rw [hsep, hderiv_id f a, hderiv_id g b]
    have hlinL : ∀ (s : Finset ℕ) (F : ℕ → Polynomial ℚ) (G : Polynomial ℚ),
        sepPoly (∑ h ∈ s, F h) G = ∑ h ∈ s, sepPoly (F h) G := by
      intro s F G; classical
      induction s using Finset.induction_on with
      | empty => apply bivPoly_ext; intro u v; simp [bivCoeff_sepPoly, bivCoeff_zero]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, sepPoly_add_left, ih]
    have hlinR : ∀ (s : Finset ℕ) (F : Polynomial ℚ) (G : ℕ → Polynomial ℚ),
        sepPoly F (∑ l ∈ s, G l) = ∑ l ∈ s, sepPoly F (G l) := by
      intro s F G; classical
      induction s using Finset.induction_on with
      | empty => apply bivPoly_ext; intro u v; simp [bivCoeff_sepPoly, bivCoeff_zero]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, sepPoly_add_right, ih]
    rw [hlinL]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hlinR]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sepPoly_smul_left, sepPoly_smul_right, ← mul_assoc, ← map_mul, ← map_mul]
    congr 3; push_cast; ring
  rw [hprod_deriv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_mul]

/-- Inner trinomial expectation for a fixed pair of embeddings `(ψ₁, ψ₂)`. -/
lemma formalExp_centAvg_mul_inner {N a b a' b' : ℕ}
    (ψ₁ : Fin (a + b) ↪ Fin N) (ψ₂ : Fin (a' + b') ↪ Fin N) :
    formalExp N (fun ω =>
      ((∏ r : Fin a, centX (ω (ψ₁ ⟨r.val, by omega⟩))) *
       (∏ s : Fin b, centY (ω (ψ₁ ⟨a + s.val, by omega⟩)))) *
      ((∏ r : Fin a', centX (ω (ψ₂ ⟨r.val, by omega⟩))) *
       (∏ s : Fin b', centY (ω (ψ₂ ⟨a' + s.val, by omega⟩))))) =
    if Finset.univ.image ψ₁ = Finset.univ.image ψ₂ then
      let X1 := (Finset.univ : Finset (Fin a)).image (fun r => ψ₁ ⟨r.val, by omega⟩)
      let Y1 := (Finset.univ : Finset (Fin b)).image (fun s => ψ₁ ⟨a + s.val, by omega⟩)
      let X2 := (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩)
      let Y2 := (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩)
      sepPoly (weightA ^ (X1 ∩ X2).card * Polynomial.X ^ ((X1 ∩ Y2).card + (Y1 ∩ X2).card))
              (weightA ^ (Y1 ∩ Y2).card * (1 - Polynomial.X) ^ ((X1 ∩ Y2).card + (Y1 ∩ X2).card))
    else 0 := by
  let X1 := (Finset.univ : Finset (Fin a)).image (fun r => ψ₁ ⟨r.val, by omega⟩)
  let Y1 := (Finset.univ : Finset (Fin b)).image (fun s => ψ₁ ⟨a + s.val, by omega⟩)
  let X2 := (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩)
  let Y2 := (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩)
  have hXY1 : Disjoint X1 Y1 := by
    rw [Finset.disjoint_left]; intro t h1 h2
    rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
    have hv := congrArg Fin.val (ψ₁.injective heq); simp only at hv; omega
  have hXY2 : Disjoint X2 Y2 := by
    rw [Finset.disjoint_left]; intro t h1 h2
    rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
    have hv := congrArg Fin.val (ψ₂.injective heq); simp only at hv; omega
  have hu1 : X1 ∪ Y1 = Finset.univ.image ψ₁ := by
    ext t; simp only [X1, Y1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨⟨r.val, by omega⟩, rfl⟩
      · exact ⟨⟨a + s.val, by omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val < a
      · left; exact ⟨⟨j.val, hj⟩, rfl⟩
      · right; exact ⟨⟨j.val - a, by omega⟩, by congr 1; exact Fin.ext (by simp; omega)⟩
  have hu2 : X2 ∪ Y2 = Finset.univ.image ψ₂ := by
    ext t; simp only [X2, Y2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨⟨r.val, by omega⟩, rfl⟩
      · exact ⟨⟨a' + s.val, by omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val < a'
      · left; exact ⟨⟨j.val, hj⟩, rfl⟩
      · right; exact ⟨⟨j.val - a', by omega⟩, by congr 1; exact Fin.ext (by simp; omega)⟩
  let f1 (t : Fin N) (c : Fin 3) : BivPoly :=
    (if t ∈ X1 then centX c else if t ∈ Y1 then centY c else 1) *
    (if t ∈ X2 then centX c else if t ∈ Y2 then centY c else 1)
  have hprod_eq : ∀ ω : Fin N → Fin 3,
      ((∏ r : Fin a, centX (ω (ψ₁ ⟨r.val, by omega⟩))) *
       (∏ s : Fin b, centY (ω (ψ₁ ⟨a + s.val, by omega⟩)))) *
      ((∏ r : Fin a', centX (ω (ψ₂ ⟨r.val, by omega⟩))) *
       (∏ s : Fin b', centY (ω (ψ₂ ⟨a' + s.val, by omega⟩)))) =
      ∏ t : Fin N, f1 t (ω t) := by
    intro ω
    have hpart : ∀ (m p : ℕ) (ψ : Fin (m + p) ↪ Fin N)
        (X Y : Finset (Fin N)) (hX : X = Finset.univ.image (fun r : Fin m => ψ ⟨r.val, by omega⟩))
        (hY : Y = Finset.univ.image (fun s : Fin p => ψ ⟨m + s.val, by omega⟩))
        (hd : Disjoint X Y),
        (∏ r : Fin m, centX (ω (ψ ⟨r.val, by omega⟩))) *
        (∏ s : Fin p, centY (ω (ψ ⟨m + s.val, by omega⟩))) =
        ∏ t : Fin N, (if t ∈ X then centX (ω t) else if t ∈ Y then centY (ω t) else 1) := by
      intro m p ψ X Y hX hY hd
      have h1 : ∏ r : Fin m, centX (ω (ψ ⟨r.val, by omega⟩)) = ∏ t ∈ X, centX (ω t) := by
        rw [hX, Finset.prod_image]
        intro r₁ _ r₂ _ heq; exact Fin.ext (congrArg (fun x : Fin (m + p) => x.val) (ψ.injective heq))
      have h2 : ∏ s : Fin p, centY (ω (ψ ⟨m + s.val, by omega⟩)) = ∏ t ∈ Y, centY (ω t) := by
        rw [hY, Finset.prod_image]
        intro s₁ _ s₂ _ heq; exact Fin.ext (by have hv := congrArg Fin.val (ψ.injective heq); simp only at hv; omega)
      rw [h1, h2]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t => t ∈ X)]
      have hfX : Finset.univ.filter (fun t => t ∈ X) = X := by ext t; simp
      rw [hfX]
      congr 1
      · refine Finset.prod_congr rfl fun t ht => by rw [ite_eq_left ht]
      · rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun t => t ∉ X)) (fun t => t ∈ Y)]
        have hfY : (Finset.univ.filter (fun t => t ∉ X)).filter (fun t => t ∈ Y) = Y := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro htY htX; exact Finset.disjoint_left.mp hd htX htY
        rw [hfY]
        have hYeq : ∏ t ∈ Y, (if t ∈ X then centX (ω t) else if t ∈ Y then centY (ω t) else 1) =
            ∏ t ∈ Y, centY (ω t) := by
          refine Finset.prod_congr rfl fun t ht => ?_
          rw [ite_eq_right (fun h => Finset.disjoint_left.mp hd h ht), ite_eq_left ht]
        have hRest : ∏ t ∈ (Finset.univ.filter (fun t => t ∉ X)).filter (fun t => t ∉ Y),
            (if t ∈ X then centX (ω t) else if t ∈ Y then centY (ω t) else 1) = 1 := by
          apply Finset.prod_eq_one; intro t ht
          rcases Finset.mem_filter.mp ht with ⟨h1', h2'⟩
          rw [ite_eq_right (Finset.mem_filter.mp h1').2, ite_eq_right h2']
        rw [hYeq, hRest, mul_one]
    rw [hpart a b ψ₁ X1 Y1 rfl rfl hXY1, hpart a' b' ψ₂ X2 Y2 rfl rfl hXY2, ← Finset.prod_mul_distrib]
  simp_rw [hprod_eq]
  rw [formalExp_prod]
  by_cases him : Finset.univ.image ψ₁ = Finset.univ.image ψ₂
  · rw [ite_eq_left him]
    have hfactor : ∀ t : Fin N, ∑ c : Fin 3, triW c * f1 t c =
        if t ∈ X1 ∩ X2 then sepPoly weightA 1
        else if t ∈ Y1 ∩ Y2 then sepPoly 1 weightA
        else if t ∈ (X1 ∩ Y2) ∪ (Y1 ∩ X2) then sepPoly Polynomial.X (1 - Polynomial.X)
        else 1 := by
      intro t
      have hmem_iff : (t ∈ X1 ∨ t ∈ Y1) ↔ (t ∈ X2 ∨ t ∈ Y2) := by
        have := Finset.ext_iff.mp (hu1.trans (him.trans hu2.symm)) t
        simpa [Finset.mem_union] using this
      dsimp only [f1]
      by_cases h1x : t ∈ X1
      · have h1y : t ∉ Y1 := Finset.disjoint_left.mp hXY1 h1x
        by_cases h2x : t ∈ X2
        · rw [ite_eq_left (Finset.mem_inter.mpr ⟨h1x, h2x⟩)]
          simp only [h1x, h2x, ↓reduceIte]; exact tri_exp1_centX_sq
        · have h2y : t ∈ Y2 := (hmem_iff.mp (Or.inl h1x)).resolve_left h2x
          rw [ite_eq_right (fun h => h2x (Finset.mem_inter.mp h).2),
              ite_eq_right (fun h => h1y (Finset.mem_inter.mp h).1),
              ite_eq_left (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1x, h2y⟩))]
          simp only [h1x, h2x, h2y, ↓reduceIte]; exact tri_exp1_centX_centY
      · by_cases h1y : t ∈ Y1
        · by_cases h2x : t ∈ X2
          · have h2y : t ∉ Y2 := Finset.disjoint_left.mp hXY2 h2x
            rw [ite_eq_right (fun h => h1x (Finset.mem_inter.mp h).1),
                ite_eq_right (fun h => h2y (Finset.mem_inter.mp h).2),
                ite_eq_left (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1y, h2x⟩))]
            simp only [h1x, h1y, h2x, ↓reduceIte]
            have : ∀ c : Fin 3, triW c * (centY c * centX c) = triW c * (centX c * centY c) := fun _ => by ring
            simp_rw [this]; exact tri_exp1_centX_centY
          · have h2y : t ∈ Y2 := (hmem_iff.mp (Or.inr h1y)).resolve_left h2x
            rw [ite_eq_right (fun h => h1x (Finset.mem_inter.mp h).1),
                ite_eq_left (Finset.mem_inter.mpr ⟨h1y, h2y⟩)]
            simp only [h1x, h1y, h2x, h2y, ↓reduceIte]; exact tri_exp1_centY_sq
        · have h2x : t ∉ X2 := fun h => by rcases hmem_iff.mpr (Or.inl h) with h' | h' <;> [exact h1x h'; exact h1y h']
          have h2y : t ∉ Y2 := fun h => by rcases hmem_iff.mpr (Or.inr h) with h' | h' <;> [exact h1x h'; exact h1y h']
          have hnotU : t ∉ (X1 ∩ Y2) ∪ (Y1 ∩ X2) := by
            intro h
            rcases Finset.mem_union.mp h with h' | h'
            · exact h1x (Finset.mem_inter.mp h').1
            · exact h1y (Finset.mem_inter.mp h').1
          rw [ite_eq_right (fun h => h1x (Finset.mem_inter.mp h).1),
              ite_eq_right (fun h => h1y (Finset.mem_inter.mp h).1),
              ite_eq_right hnotU]
          simp only [h1x, h1y, h2x, h2y, ↓reduceIte, mul_one]; exact sum_triW
    simp_rw [hfactor]
    have hd12 : Disjoint (X1 ∩ X2) (Y1 ∩ Y2) := by
      rw [Finset.disjoint_left]; intro t h1 h2; exact Finset.disjoint_left.mp hXY1 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
    have hd_xy : Disjoint (X1 ∩ Y2) (Y1 ∩ X2) := by
      rw [Finset.disjoint_left]; intro t h1 h2; exact Finset.disjoint_left.mp hXY1 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
    have hd13 : Disjoint (X1 ∩ X2) ((X1 ∩ Y2) ∪ (Y1 ∩ X2)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      rcases Finset.mem_union.mp h2 with h | h
      · exact Finset.disjoint_left.mp hXY2 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h).2
      · exact Finset.disjoint_left.mp hXY1 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h).1
    have hd23 : Disjoint (Y1 ∩ Y2) ((X1 ∩ Y2) ∪ (Y1 ∩ X2)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      rcases Finset.mem_union.mp h2 with h | h
      · exact Finset.disjoint_left.mp hXY1 (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h1).1
      · exact Finset.disjoint_left.mp hXY2 (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp h1).2
    have hprod_ite : ∀ (A B C : Finset (Fin N)) (u v w : BivPoly),
        Disjoint A B → Disjoint A C → Disjoint B C →
        (∏ t : Fin N, if t ∈ A then u else if t ∈ B then v else if t ∈ C then w else 1) =
        u ^ A.card * v ^ B.card * w ^ C.card := by
      intro A B C u v w hAB hAC hBC
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t => t ∈ A)]
      have hfA : Finset.univ.filter (fun t => t ∈ A) = A := by ext t; simp
      rw [hfA]
      have hpA : ∏ t ∈ A, (if t ∈ A then u else if t ∈ B then v else if t ∈ C then w else 1) = u ^ A.card := by
        rw [Finset.prod_congr rfl fun t ht => ite_eq_left ht, Finset.prod_const]
      rw [hpA, mul_assoc]; congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun t => t ∉ A)) (fun t => t ∈ B)]
      have hfB : (Finset.univ.filter (fun t => t ∉ A)).filter (fun t => t ∈ B) = B := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hB hA; exact Finset.disjoint_left.mp hAB hA hB
      rw [hfB]
      have hpB : ∏ t ∈ B, (if t ∈ A then u else if t ∈ B then v else if t ∈ C then w else 1) = v ^ B.card := by
        rw [Finset.prod_congr rfl fun t ht => by rw [ite_eq_right (fun h => Finset.disjoint_left.mp hAB h ht), ite_eq_left ht],
            Finset.prod_const]
      rw [hpB]; congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not
        ((Finset.univ.filter (fun t => t ∉ A)).filter (fun t => t ∉ B)) (fun t => t ∈ C)]
      have hfC : ((Finset.univ.filter (fun t => t ∉ A)).filter (fun t => t ∉ B)).filter (fun t => t ∈ C) = C := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hC; exact ⟨fun hA => Finset.disjoint_left.mp hAC hA hC, fun hB => Finset.disjoint_left.mp hBC hB hC⟩
      rw [hfC]
      have hpC : ∏ t ∈ C, (if t ∈ A then u else if t ∈ B then v else if t ∈ C then w else 1) = w ^ C.card := by
        rw [Finset.prod_congr rfl fun t ht => by
          rw [ite_eq_right (fun h => Finset.disjoint_left.mp hAC h ht),
              ite_eq_right (fun h => Finset.disjoint_left.mp hBC h ht), ite_eq_left ht], Finset.prod_const]
      have hp1 : ∏ t ∈ ((Finset.univ.filter (fun t => t ∉ A)).filter (fun t => t ∉ B)).filter (fun t => t ∉ C),
          (if t ∈ A then u else if t ∈ B then v else if t ∈ C then w else 1) = 1 := by
        apply Finset.prod_eq_one; intro t ht
        rcases Finset.mem_filter.mp ht with ⟨h12, hC⟩
        rcases Finset.mem_filter.mp h12 with ⟨h1', hB⟩
        rw [ite_eq_right (Finset.mem_filter.mp h1').2, ite_eq_right hB, ite_eq_right hC]
      rw [hpC, hp1, mul_one]
    rw [hprod_ite _ _ _ _ _ _ hd12 hd13 hd23, Finset.card_union_of_disjoint hd_xy,
        sepPoly_pow, sepPoly_pow, sepPoly_pow, sepPoly_mul, sepPoly_mul,
        one_pow, one_pow, mul_one, one_mul]
  · rw [ite_eq_right him]
    have hex : ∃ t : Fin N, (t ∈ X1 ∪ Y1 ∧ t ∉ X2 ∪ Y2) ∨ (t ∉ X1 ∪ Y1 ∧ t ∈ X2 ∪ Y2) := by
      rw [hu1, hu2]
      by_contra hall; push Not at hall
      apply him; ext t
      constructor
      · intro h1; exact (hall t).1 h1
      · intro h2; by_contra h1; exact (hall t).2 h1 h2
    rcases hex with ⟨t0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
      have h2x : t0 ∉ X2 := fun h => h2 (Finset.mem_union_left _ h)
      have h2y : t0 ∉ Y2 := fun h => h2 (Finset.mem_union_right _ h)
      dsimp only [f1]
      simp only [h2x, h2y, ↓reduceIte, mul_one]
      rcases Finset.mem_union.mp h1 with h1x | h1y
      · simp only [h1x, ↓reduceIte]; exact tri_exp1_centX
      · have h1x : t0 ∉ X1 := fun h => Finset.disjoint_left.mp hXY1 h h1y
        simp only [h1x, h1y, ↓reduceIte]; exact tri_exp1_centY
    · refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
      have h1x : t0 ∉ X1 := fun h => h1 (Finset.mem_union_left _ h)
      have h1y : t0 ∉ Y1 := fun h => h1 (Finset.mem_union_right _ h)
      dsimp only [f1]
      simp only [h1x, h1y, ↓reduceIte, one_mul]
      rcases Finset.mem_union.mp h2 with h2x | h2y
      · simp only [h2x, ↓reduceIte]; exact tri_exp1_centX
      · have h2x : t0 ∉ X2 := fun h => Finset.disjoint_left.mp hXY2 h h2y
        simp only [h2x, h2y, ↓reduceIte]; exact tri_exp1_centY

/-- Fiber sum over `ψ₂` having the same image as a fixed `ψ₁` (when `a + b = a' + b'`). -/
lemma formalExp_centAvg_mul_for_psi1 {N a b a' b' : ℕ} (hlen : a + b = a' + b')
    (ψ₁ : Fin (a + b) ↪ Fin N) :
    (∑ ψ₂ : Fin (a' + b') ↪ Fin N,
      if Finset.univ.image ψ₁ = Finset.univ.image ψ₂ then
        let X1 := (Finset.univ : Finset (Fin a)).image (fun r => ψ₁ ⟨r.val, by omega⟩)
        let Y1 := (Finset.univ : Finset (Fin b)).image (fun s => ψ₁ ⟨a + s.val, by omega⟩)
        let X2 := (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩)
        let Y2 := (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩)
        sepPoly (weightA ^ (X1 ∩ X2).card * Polynomial.X ^ ((X1 ∩ Y2).card + (Y1 ∩ X2).card))
                (weightA ^ (Y1 ∩ Y2).card * (1 - Polynomial.X) ^ ((X1 ∩ Y2).card + (Y1 ∩ X2).card))
      else 0) =
    ∑ x ∈ Finset.range (min a a' + 1),
      if a - x ≤ b' ∧ a' - x ≤ b then
        let z := a - x; let w := a' - x; let y := b - w
        Polynomial.C (Polynomial.C (((a.factorial * b.factorial * a'.factorial * b'.factorial : ℕ) : ℚ) /
          ((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ))) *
          sepPoly (weightA ^ x * Polynomial.X ^ (z + w)) (weightA ^ y * (1 - Polynomial.X) ^ (z + w))
      else 0 := by
  let X1 := (Finset.univ : Finset (Fin a)).image (fun r => ψ₁ ⟨r.val, by omega⟩)
  let Y1 := (Finset.univ : Finset (Fin b)).image (fun s => ψ₁ ⟨a + s.val, by omega⟩)
  have hX1_card : X1.card = a := by
    dsimp only [X1]
    have hinj : Function.Injective (fun r : Fin a => ψ₁ ⟨r.val, by omega⟩) :=
      fun _ _ h => Fin.ext (congrArg (fun x : Fin (a + b) => x.val) (ψ₁.injective h))
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hY1_card : Y1.card = b := by
    dsimp only [Y1]
    have hinj : Function.Injective (fun s : Fin b => ψ₁ ⟨a + s.val, by omega⟩) :=
      fun _ _ h => Fin.ext (by have hv := congrArg Fin.val (ψ₁.injective h); simp only at hv; omega)
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hXY1 : Disjoint X1 Y1 := by
    rw [Finset.disjoint_left]; intro t h1 h2
    rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
    have hv := congrArg Fin.val (ψ₁.injective heq); simp only at hv; omega
  have hu1 : X1 ∪ Y1 = Finset.univ.image ψ₁ := by
    ext t; simp only [X1, Y1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨⟨r.val, by omega⟩, rfl⟩
      · exact ⟨⟨a + s.val, by omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val < a
      · left; exact ⟨⟨j.val, hj⟩, rfl⟩
      · right; exact ⟨⟨j.val - a, by omega⟩, by congr 1; exact Fin.ext (by simp; omega)⟩
  rw [← Finset.sum_filter]
  let Valid2 : Finset (Fin (a' + b') ↪ Fin N) := (Finset.univ : Finset (Fin (a' + b') ↪ Fin N)).filter
    (fun ψ₂ : Fin (a' + b') ↪ Fin N => Finset.univ.image ψ₁ = Finset.univ.image ψ₂)
  let xOf (ψ₂ : Fin (a' + b') ↪ Fin N) : ℕ :=
    (X1 ∩ (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩)).card
  have hmaps : ∀ ψ₂ ∈ Valid2, xOf ψ₂ ∈ Finset.range (min a a' + 1) := by
    intro ψ₂ _
    rw [Finset.mem_range]
    have h1 : xOf ψ₂ ≤ a := le_trans (Finset.card_le_card Finset.inter_subset_left) (by rw [hX1_card])
    have h2 : xOf ψ₂ ≤ a' := le_trans (Finset.card_le_card Finset.inter_subset_right)
      (le_trans Finset.card_image_le (by simp))
    have hmin : xOf ψ₂ ≤ min a a' := le_min h1 h2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hx_mem => ?_
  have hx_le : x ≤ a ∧ x ≤ a' := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx_mem))
  by_cases hx : a - x ≤ b' ∧ a' - x ≤ b
  · rw [ite_eq_left hx]
    have hterm : ∀ ψ₂ ∈ Valid2.filter (fun ψ₂ => xOf ψ₂ = x),
        let X2 := (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩)
        let Y2 := (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩)
        sepPoly (weightA ^ (X1 ∩ X2).card * Polynomial.X ^ ((X1 ∩ Y2).card + (Y1 ∩ X2).card))
                (weightA ^ (Y1 ∩ Y2).card * (1 - Polynomial.X) ^ ((X1 ∩ Y2).card + (Y1 ∩ X2).card)) =
        sepPoly (weightA ^ x * Polynomial.X ^ ((a - x) + (a' - x)))
                (weightA ^ (b - (a' - x)) * (1 - Polynomial.X) ^ ((a - x) + (a' - x))) := by
      intro ψ₂ hψ₂
      have hV := (Finset.mem_filter.mp (Finset.mem_filter.mp hψ₂).1).2
      have hxc : xOf ψ₂ = x := (Finset.mem_filter.mp hψ₂).2
      let X2 := (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩)
      let Y2 := (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩)
      have hX2_card : X2.card = a' := by
        dsimp only [X2]
        have hinj : Function.Injective (fun r : Fin a' => ψ₂ ⟨r.val, by omega⟩) :=
          fun _ _ h => Fin.ext (congrArg (fun x : Fin (a' + b') => x.val) (ψ₂.injective h))
        rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
      have hXY2 : Disjoint X2 Y2 := by
        rw [Finset.disjoint_left]; intro t h1 h2
        rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
        have hv := congrArg Fin.val (ψ₂.injective heq); simp only at hv; omega
      have hu2 : X2 ∪ Y2 = Finset.univ.image ψ₂ := by
        ext t; simp only [X2, Y2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨r, rfl⟩ | ⟨s, rfl⟩)
          · exact ⟨⟨r.val, by omega⟩, rfl⟩
          · exact ⟨⟨a' + s.val, by omega⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          by_cases hj : j.val < a'
          · left; exact ⟨⟨j.val, hj⟩, rfl⟩
          · right; exact ⟨⟨j.val - a', by omega⟩, by congr 1; exact Fin.ext (by dsimp only; omega)⟩
      have h12 : (X1 ∩ Y2).card = a - x := by
        have hu : (X1 ∩ X2) ∪ (X1 ∩ Y2) = X1 := by
          rw [← Finset.inter_union_distrib_left, hu2, ← hV, ← hu1]
          exact Finset.inter_eq_left.mpr Finset.subset_union_left
        have hd : Disjoint (X1 ∩ X2) (X1 ∩ Y2) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          exact Finset.disjoint_left.mp hXY2 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, hX1_card] at hc
        have hx_eq : (X1 ∩ X2).card = x := hxc
        omega
      have h21 : (Y1 ∩ X2).card = a' - x := by
        have hu : (X1 ∩ X2) ∪ (Y1 ∩ X2) = X2 := by
          rw [← Finset.union_inter_distrib_right, hu1, hV, ← hu2]
          exact Finset.inter_eq_right.mpr Finset.subset_union_left
        have hd : Disjoint (X1 ∩ X2) (Y1 ∩ X2) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          exact Finset.disjoint_left.mp hXY1 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, hX2_card] at hc
        have hx_eq : (X1 ∩ X2).card = x := hxc
        omega
      have h22 : (Y1 ∩ Y2).card = b - (a' - x) := by
        have hu : (Y1 ∩ X2) ∪ (Y1 ∩ Y2) = Y1 := by
          rw [← Finset.inter_union_distrib_left, hu2, ← hV, ← hu1]
          exact Finset.inter_eq_left.mpr Finset.subset_union_right
        have hd : Disjoint (Y1 ∩ X2) (Y1 ∩ Y2) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          exact Finset.disjoint_left.mp hXY2 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, hY1_card, h21] at hc; omega
      change sepPoly (weightA ^ (X1 ∩ X2).card * Polynomial.X ^ ((X1 ∩ Y2).card + (Y1 ∩ X2).card))
                     (weightA ^ (Y1 ∩ Y2).card * (1 - Polynomial.X) ^ ((X1 ∩ Y2).card + (Y1 ∩ X2).card)) = _
      rw [show (X1 ∩ X2).card = x from hxc, h12, h21, h22]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hfib_x : (Valid2.filter (fun ψ₂ => xOf ψ₂ = x)).card =
        a.choose x * b.choose (a' - x) * a'.factorial * b'.factorial := by
      let UVset := X1.powersetCard x ×ˢ Y1.powersetCard (a' - x)
      have hUV_card : UVset.card = a.choose x * b.choose (a' - x) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hX1_card, hY1_card]
      let fUV (ψ₂ : Fin (a' + b') ↪ Fin N) : Finset (Fin N) × Finset (Fin N) :=
        (X1 ∩ (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩),
         Y1 ∩ (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩))
      have hmaps_UV : ∀ ψ₂ ∈ Valid2.filter (fun ψ₂ => xOf ψ₂ = x), fUV ψ₂ ∈ UVset := by
        intro ψ₂ hψ₂
        have hV := (Finset.mem_filter.mp (Finset.mem_filter.mp hψ₂).1).2
        have hxc : xOf ψ₂ = x := (Finset.mem_filter.mp hψ₂).2
        let X2 := (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩)
        have hX2_card : X2.card = a' := by
          dsimp only [X2]
          have hinj : Function.Injective (fun r : Fin a' => ψ₂ ⟨r.val, by omega⟩) :=
            fun _ _ h => Fin.ext (congrArg (fun x : Fin (a' + b') => x.val) (ψ₂.injective h))
          rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
        have hX2_sub : X2 ⊆ X1 ∪ Y1 := by
          rw [hu1, hV]; intro t ht
          rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨r.val, by omega⟩, Finset.mem_univ _, rfl⟩
        have h21 : (Y1 ∩ X2).card = a' - x := by
          have hu : (X1 ∩ X2) ∪ (Y1 ∩ X2) = X2 := by
            rw [← Finset.union_inter_distrib_right]; exact Finset.inter_eq_right.mpr hX2_sub
          have hd : Disjoint (X1 ∩ X2) (Y1 ∩ X2) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            exact Finset.disjoint_left.mp hXY1 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
          have hc := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hd, hX2_card] at hc
          have hx_eq : (X1 ∩ X2).card = x := hxc
          omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hxc⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, h21⟩⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps_UV]
      have hfib_UV : ∀ UV ∈ UVset,
          ((Valid2.filter (fun ψ₂ => xOf ψ₂ = x)).filter (fun ψ₂ => fUV ψ₂ = UV)).card =
          a'.factorial * b'.factorial := by
        intro ⟨U, V⟩ hUV
        rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
        rcases Finset.mem_powersetCard.mp hU with ⟨hUX1, hUc⟩
        rcases Finset.mem_powersetCard.mp hV with ⟨hVY1, hVc⟩
        let A2 := U ∪ V
        let B2 := (X1 ∪ Y1) \ A2
        have hdUV : Disjoint U V := Disjoint.mono hUX1 hVY1 hXY1
        have hA2_sub : A2 ⊆ X1 ∪ Y1 := Finset.union_subset_union hUX1 hVY1
        have hA2_card : A2.card = a' := by rw [Finset.card_union_of_disjoint hdUV, hUc, hVc]; omega
        have hB2_card : B2.card = b' := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA2_sub, Finset.card_union_of_disjoint hXY1, hX1_card, hY1_card, hA2_card]; omega
        have hbij : ((Valid2.filter (fun ψ₂ => xOf ψ₂ = x)).filter (fun ψ₂ => fUV ψ₂ = (U, V))).card =
            Fintype.card ((Fin a' ≃ A2) × (Fin b' ≃ B2)) := by
          rw [← Finset.card_univ]
          have hA2_eq : ∀ ψ₂, ψ₂ ∈ (Valid2.filter (fun ψ₂ => xOf ψ₂ = x)).filter (fun ψ₂ => fUV ψ₂ = (U, V)) →
              (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩) = A2 ∧
              (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩) = B2 := by
            intro ψ₂ hψ₂
            have hVal := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hψ₂).1).1).2
            have hf := (Finset.mem_filter.mp hψ₂).2
            have hUeq : X1 ∩ (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩) = U :=
              congrArg Prod.fst hf
            have hVeq : Y1 ∩ (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩) = V :=
              congrArg Prod.snd hf
            have hX2_sub : (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩) ⊆ X1 ∪ Y1 := by
              rw [hu1, hVal]; intro t ht; rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
              exact Finset.mem_image.mpr ⟨⟨r.val, by omega⟩, Finset.mem_univ _, rfl⟩
            have hX2 : (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩) = A2 := by
              calc (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩)
                  = (X1 ∪ Y1) ∩ (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩) :=
                      (Finset.inter_eq_right.mpr hX2_sub).symm
                _ = U ∪ V := by rw [Finset.union_inter_distrib_right, hUeq, hVeq]
            have hY2 : (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩) = B2 := by
              have hd : Disjoint ((Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩))
                  ((Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩)) := by
                rw [Finset.disjoint_left]; intro t h1 h2
                rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
                have hv := congrArg Fin.val (ψ₂.injective heq); simp only at hv; omega
              have hu : (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩) ∪
                  (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩) = X1 ∪ Y1 := by
                rw [hu1, hVal]
                ext t; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨r, rfl⟩ | ⟨s, rfl⟩)
                  · exact ⟨⟨r.val, by omega⟩, rfl⟩
                  · exact ⟨⟨a' + s.val, by omega⟩, rfl⟩
                · rintro ⟨j, rfl⟩
                  by_cases hj : j.val < a'
                  · left; exact ⟨⟨j.val, hj⟩, rfl⟩
                  · right; exact ⟨⟨j.val - a', by omega⟩, by congr 1; exact Fin.ext (by dsimp only; omega)⟩
              rw [hX2] at hd hu
              ext t; simp only [B2, Finset.mem_sdiff]
              constructor
              · intro ht; exact ⟨hu ▸ Finset.mem_union_right _ ht, fun hA => Finset.disjoint_left.mp hd hA ht⟩
              · rintro ⟨hU', hnot⟩
                rw [← hu] at hU'; exact (Finset.mem_union.mp hU').resolve_left hnot
            exact ⟨hX2, hY2⟩
          refine Finset.card_bij (fun ψ₂ hψ₂ =>
            (Equiv.ofBijective (fun r : Fin a' => ⟨ψ₂ ⟨r.val, by omega⟩,
                (hA2_eq ψ₂ hψ₂).1 ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun r₁ r₂ heq => Fin.ext (congrArg (fun x : Fin (a' + b') => x.val) (ψ₂.injective (congrArg Subtype.val heq))),
                 by rw [Fintype.card_fin, Fintype.card_coe, hA2_card]⟩),
             Equiv.ofBijective (fun s : Fin b' => ⟨ψ₂ ⟨a' + s.val, by omega⟩,
                (hA2_eq ψ₂ hψ₂).2 ▸ Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun s₁ s₂ heq => Fin.ext (by have hv := congrArg Fin.val (ψ₂.injective (congrArg Subtype.val heq)); simp only at hv; omega),
                 by rw [Fintype.card_fin, Fintype.card_coe, hB2_card]⟩))) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro ψ₂a _ ψ₂b _ heq
            have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
            ext j
            by_cases hj : j.val < a'
            · exact congrArg (fun e : Fin a' ≃ A2 => (e ⟨j.val, hj⟩).1.val) h1
            · have hs := congrArg (fun e : Fin b' ≃ B2 => (e ⟨j.val - a', by omega⟩).1.val) h2
              have he : (⟨a' + (j.val - a'), by omega⟩ : Fin (a' + b')) = j := Fin.ext (by dsimp only; omega)
              change (ψ₂a ⟨a' + (j.val - a'), by omega⟩).val = (ψ₂b ⟨a' + (j.val - a'), by omega⟩).val at hs
              rwa [he] at hs
          · intro ⟨e1, e2⟩ _
            let fn : Fin (a' + b') → Fin N := fun j =>
              if hj : j.val < a' then (e1 ⟨j.val, hj⟩).1 else (e2 ⟨j.val - a', by omega⟩).1
            have hinj : Function.Injective fn := by
              intro j₁ j₂ heq; dsimp only [fn] at heq
              split_ifs at heq with h1 h2 h2
              · exact Fin.ext (congrArg (fun x : Fin a' => x.val) (e1.injective (Subtype.ext heq)))
              · exfalso; exact (Finset.mem_sdiff.mp (e2 ⟨j₂.val - a', by omega⟩).2).2 (heq ▸ (e1 ⟨j₁.val, h1⟩).2)
              · exfalso; exact (Finset.mem_sdiff.mp (e2 ⟨j₁.val - a', by omega⟩).2).2 (heq.symm ▸ (e1 ⟨j₂.val, h2⟩).2)
              · have hv := congrArg (fun x : Fin b' => x.val) (e2.injective (Subtype.ext heq)); simp only at hv; exact Fin.ext (by omega)
            let ψ₂ : Fin (a' + b') ↪ Fin N := ⟨fn, hinj⟩
            have hX2_img : (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩) = A2 := by
              ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and, ψ₂, fn]
              constructor
              · rintro ⟨r, rfl⟩; change (if hj : r.val < a' then (e1 ⟨r.val, hj⟩).1 else _) ∈ A2; rw [dite_eq_left r.isLt]; exact (e1 r).2
              · intro ht; refine ⟨e1.symm ⟨t, ht⟩, ?_⟩
                change (if hj : (e1.symm ⟨t, ht⟩).val < a' then (e1 ⟨(e1.symm ⟨t, ht⟩).val, hj⟩).1 else _) = t
                rw [dite_eq_left (e1.symm ⟨t, ht⟩).isLt]; exact congrArg Subtype.val (e1.apply_symm_apply ⟨t, ht⟩)
            have hY2_img : (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩) = B2 := by
              ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and, ψ₂, fn]
              constructor
              · rintro ⟨s, rfl⟩; change (if hj : a' + s.val < a' then _ else (e2 ⟨a' + s.val - a', by omega⟩).1) ∈ B2
                rw [dite_eq_right (by omega)]; exact (e2 ⟨a' + s.val - a', by omega⟩).2
              · intro ht; refine ⟨e2.symm ⟨t, ht⟩, ?_⟩
                change (if hj : a' + (e2.symm ⟨t, ht⟩).val < a' then _ else (e2 ⟨a' + (e2.symm ⟨t, ht⟩).val - a', by omega⟩).1) = t
                rw [dite_eq_right (by omega)]
                have hidx : (⟨a' + (e2.symm ⟨t, ht⟩).val - a', by omega⟩ : Fin b') = e2.symm ⟨t, ht⟩ := Fin.ext (by dsimp only; omega)
                rw [hidx]; exact congrArg Subtype.val (e2.apply_symm_apply ⟨t, ht⟩)
            have him_eq : Finset.univ.image ψ₁ = Finset.univ.image ψ₂ := by
              rw [← hu1]
              have hu2' : Finset.univ.image ψ₂ = A2 ∪ B2 := by
                rw [← hX2_img, ← hY2_img]
                ext t; simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨j, rfl⟩
                  by_cases hj : j.val < a'
                  · left; exact ⟨⟨j.val, hj⟩, rfl⟩
                  · right; exact ⟨⟨j.val - a', by omega⟩, by congr 1; exact Fin.ext (by dsimp only; omega)⟩
                · rintro (⟨r, rfl⟩ | ⟨s, rfl⟩)
                  · exact ⟨⟨r.val, by omega⟩, rfl⟩
                  · exact ⟨⟨a' + s.val, by omega⟩, rfl⟩
              rw [hu2', Finset.union_sdiff_of_subset hA2_sub]
            have hU_eq : X1 ∩ A2 = U := by
              dsimp only [A2]; rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hUX1,
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_right hVY1 hXY1), Finset.union_empty]
            have hV_eq : Y1 ∩ A2 = V := by
              dsimp only [A2]; rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hVY1,
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_right hUX1 hXY1.symm), Finset.empty_union]
            refine ⟨ψ₂, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, him_eq⟩, ?_⟩, ?_⟩, ?_⟩
            · dsimp only [xOf]; rw [hX2_img, hU_eq, hUc]
            · dsimp only [fUV]; rw [hX2_img, hU_eq, hV_eq]
            · apply Prod.ext <;> ext j
              · change (fn ⟨j.val, by omega⟩).val = (e1 j).1.val; dsimp only [fn]; rw [dite_eq_left j.isLt]
              · change (fn ⟨a' + j.val, by omega⟩).val = (e2 j).1.val; dsimp only [fn]; rw [dite_eq_right (by simp)]
                have hidx : (⟨a' + j.val - a', by omega⟩ : Fin b') = j := Fin.ext (by dsimp only; omega)
                rw [hidx]
        have hca : Fintype.card (Fin a' ≃ A2) = a'.factorial := by
          rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin a'))
              (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hA2_card])).symm),
              Fintype.card_perm, Fintype.card_fin]
        have hcb : Fintype.card (Fin b' ≃ B2) = b'.factorial := by
          rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin b'))
              (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hB2_card])).symm),
              Fintype.card_perm, Fintype.card_fin]
        rw [hbij, Fintype.card_prod, hca, hcb]
      rw [Finset.sum_congr rfl hfib_UV, Finset.sum_const, hUV_card, smul_eq_mul]; ring
    rw [hfib_x]
    have hch_eq : ((a.choose x * b.choose (a' - x) * a'.factorial * b'.factorial : ℕ) : ℚ) =
        ((a.factorial * b.factorial * a'.factorial * b'.factorial : ℕ) : ℚ) /
        ((x.factorial * (b - (a' - x)).factorial * (a - x).factorial * (a' - x).factorial : ℕ) : ℚ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hx_le.1
      have h2 := Nat.choose_mul_factorial_mul_factorial hx.2
      have hnat : (a.choose x * b.choose (a' - x) * a'.factorial * b'.factorial) *
          (x.factorial * (b - (a' - x)).factorial * (a - x).factorial * (a' - x).factorial) =
          a.factorial * b.factorial * a'.factorial * b'.factorial := by
        calc (a.choose x * b.choose (a' - x) * a'.factorial * b'.factorial) *
              (x.factorial * (b - (a' - x)).factorial * (a - x).factorial * (a' - x).factorial)
            = (a.choose x * x.factorial * (a - x).factorial) *
              (b.choose (a' - x) * (a' - x).factorial * (b - (a' - x)).factorial) *
              a'.factorial * b'.factorial := by ring
          _ = a.factorial * b.factorial * a'.factorial * b'.factorial := by rw [h1, h2]
      have hne : ((x.factorial * (b - (a' - x)).factorial * (a - x).factorial * (a' - x).factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by positivity)
      exact (eq_div_iff hne).mpr (by exact_mod_cast hnat)
    have hcast : ((a.choose x * b.choose (a' - x) * a'.factorial * b'.factorial : ℕ) : BivPoly) =
        Polynomial.C (Polynomial.C ((a.choose x * b.choose (a' - x) * a'.factorial * b'.factorial : ℕ) : ℚ)) := by simp
    rw [hcast, hch_eq]
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero; intro ψ₂ hψ₂
    exfalso
    have hV := (Finset.mem_filter.mp (Finset.mem_filter.mp hψ₂).1).2
    have hxc : xOf ψ₂ = x := (Finset.mem_filter.mp hψ₂).2
    let X2 := (Finset.univ : Finset (Fin a')).image (fun r => ψ₂ ⟨r.val, by omega⟩)
    let Y2 := (Finset.univ : Finset (Fin b')).image (fun s => ψ₂ ⟨a' + s.val, by omega⟩)
    have hX2_card : X2.card = a' := by
      dsimp only [X2]
      have hinj : Function.Injective (fun r : Fin a' => ψ₂ ⟨r.val, by omega⟩) :=
        fun _ _ h => Fin.ext (congrArg (fun x : Fin (a' + b') => x.val) (ψ₂.injective h))
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    have hY2_card : Y2.card = b' := by
      dsimp only [Y2]
      have hinj : Function.Injective (fun s : Fin b' => ψ₂ ⟨a' + s.val, by omega⟩) :=
        fun _ _ h => Fin.ext (by have hv := congrArg Fin.val (ψ₂.injective h); simp only at hv; omega)
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    have hXY2 : Disjoint X2 Y2 := by
      rw [Finset.disjoint_left]; intro t h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
      have hv := congrArg Fin.val (ψ₂.injective heq); simp only at hv; omega
    have hu2 : X2 ∪ Y2 = Finset.univ.image ψ₂ := by
      ext t; simp only [X2, Y2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨r, rfl⟩ | ⟨s, rfl⟩)
        · exact ⟨⟨r.val, by omega⟩, rfl⟩
        · exact ⟨⟨a' + s.val, by omega⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        by_cases hj : j.val < a'
        · left; exact ⟨⟨j.val, hj⟩, rfl⟩
        · right; exact ⟨⟨j.val - a', by omega⟩, by congr 1; exact Fin.ext (by dsimp only; omega)⟩
    have h12 : (X1 ∩ Y2).card = a - x := by
      have hu : (X1 ∩ X2) ∪ (X1 ∩ Y2) = X1 := by
        rw [← Finset.inter_union_distrib_left, hu2, ← hV, ← hu1]
        exact Finset.inter_eq_left.mpr Finset.subset_union_left
      have hd : Disjoint (X1 ∩ X2) (X1 ∩ Y2) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        exact Finset.disjoint_left.mp hXY2 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, hX1_card] at hc
      have hx_eq : (X1 ∩ X2).card = x := hxc
      omega
    have h21 : (Y1 ∩ X2).card = a' - x := by
      have hu : (X1 ∩ X2) ∪ (Y1 ∩ X2) = X2 := by
        rw [← Finset.union_inter_distrib_right, hu1, hV, ← hu2]
        exact Finset.inter_eq_right.mpr Finset.subset_union_left
      have hd : Disjoint (X1 ∩ X2) (Y1 ∩ X2) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        exact Finset.disjoint_left.mp hXY1 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, hX2_card] at hc
      have hx_eq : (X1 ∩ X2).card = x := hxc
      omega
    have hle1 : a - x ≤ b' := by
      rw [← h12]; exact le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [hY2_card])
    have hle2 : a' - x ≤ b := by
      rw [← h21]; exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by rw [hY1_card])
    exact hx ⟨hle1, hle2⟩

/-- Exact trinomial expectation of `centAvg N a b ω * centAvg N a' b' ω`:
vanishes unless `a + b = a' + b' = j`, and equals
`(1 / (N)_j) * ∑_{x+z=a, y+w=b, x+w=a', y+z=b'} (a! b! a'! b'! / (x! y! z! w!)) * A(u)^x A(v)^y [u(1-v)]^{z+w}`! -/
lemma formalExp_centAvg_mul {N a b a' b' : ℕ} (_hab : a + b ≤ N) (hab' : a' + b' ≤ N) :
    formalExp N (fun ω => centAvg N a b ω * centAvg N a' b' ω) =
    if a + b = a' + b' then
      Polynomial.C (Polynomial.C (((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹)) *
        ∑ x ∈ Finset.range (min a a' + 1),
          if a - x ≤ b' ∧ a' - x ≤ b then
            let z := a - x; let w := a' - x; let y := b - w
            Polynomial.C (Polynomial.C (((a.factorial * b.factorial * a'.factorial * b'.factorial : ℕ) : ℚ) /
              ((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ))) *
              sepPoly (weightA ^ x * Polynomial.X ^ (z + w)) (weightA ^ y * (1 - Polynomial.X) ^ (z + w))
          else 0
    else 0 := by
  have hswap :
      formalExp N (fun ω => centAvg N a b ω * centAvg N a' b' ω) =
      Polynomial.C (Polynomial.C (((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹ *
          ((N.descFactorial (a' + b') : ℕ) : ℚ)⁻¹)) *
        ∑ ψ₁ : Fin (a + b) ↪ Fin N, ∑ ψ₂ : Fin (a' + b') ↪ Fin N,
          formalExp N (fun ω =>
            ((∏ r : Fin a, centX (ω (ψ₁ ⟨r.val, by omega⟩))) *
             (∏ s : Fin b, centY (ω (ψ₁ ⟨a + s.val, by omega⟩)))) *
            ((∏ r : Fin a', centX (ω (ψ₂ ⟨r.val, by omega⟩))) *
             (∏ s : Fin b', centY (ω (ψ₂ ⟨a' + s.val, by omega⟩))))) := by
    unfold formalExp centAvg
    let c1 : BivPoly := Polynomial.C (Polynomial.C (((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹))
    let c2 : BivPoly := Polynomial.C (Polynomial.C (((N.descFactorial (a' + b') : ℕ) : ℚ)⁻¹))
    have hc12 : Polynomial.C (Polynomial.C (((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹ *
        ((N.descFactorial (a' + b') : ℕ) : ℚ)⁻¹)) = c1 * c2 := by rw [map_mul, map_mul]
    rw [hc12]
    have h1 : ∀ ω : Fin N → Fin 3,
        (∏ t : Fin N, triW (ω t)) *
          ((c1 * ∑ ψ₁ : Fin (a + b) ↪ Fin N,
              (∏ r : Fin a, centX (ω (ψ₁ ⟨r.val, by omega⟩))) *
              (∏ s : Fin b, centY (ω (ψ₁ ⟨a + s.val, by omega⟩)))) *
           (c2 * ∑ ψ₂ : Fin (a' + b') ↪ Fin N,
              (∏ r : Fin a', centX (ω (ψ₂ ⟨r.val, by omega⟩))) *
              (∏ s : Fin b', centY (ω (ψ₂ ⟨a' + s.val, by omega⟩))))) =
        (c1 * c2) *
          ∑ ψ₁ : Fin (a + b) ↪ Fin N, ∑ ψ₂ : Fin (a' + b') ↪ Fin N,
            (∏ t : Fin N, triW (ω t)) *
              (((∏ r : Fin a, centX (ω (ψ₁ ⟨r.val, by omega⟩))) *
                (∏ s : Fin b, centY (ω (ψ₁ ⟨a + s.val, by omega⟩)))) *
               ((∏ r : Fin a', centX (ω (ψ₂ ⟨r.val, by omega⟩))) *
                (∏ s : Fin b', centY (ω (ψ₂ ⟨a' + s.val, by omega⟩))))) := by
      intro ω
      have hre : ∀ (W c1' c2' S1 S2 : BivPoly),
          W * ((c1' * S1) * (c2' * S2)) = (c1' * c2') * (W * (S1 * S2)) := fun _ _ _ _ _ => by ring
      rw [hre]; congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun ω _ => h1 ω, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun ψ₁ _ => Finset.sum_comm
  rw [hswap]
  simp_rw [formalExp_centAvg_mul_inner]
  by_cases hlen : a + b = a' + b'
  · rw [ite_eq_left hlen]
    simp_rw [formalExp_centAvg_mul_for_psi1 hlen]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc]
    have hcast : ((N.descFactorial (a + b) : ℕ) : BivPoly) =
        Polynomial.C (Polynomial.C ((N.descFactorial (a + b) : ℕ) : ℚ)) := by simp
    rw [hcast, ← map_mul, ← map_mul, hlen]
    have hne : ((N.descFactorial (a' + b') : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hab'))
    congr 1; congr 2; field_simp [hne]
  · rw [ite_eq_right hlen]
    have hzero : ∀ (ψ₁ : Fin (a + b) ↪ Fin N) (ψ₂ : Fin (a' + b') ↪ Fin N),
        Finset.univ.image ψ₁ ≠ Finset.univ.image ψ₂ := by
      intro ψ₁ ψ₂ heq
      have hc := congrArg Finset.card heq
      rw [Finset.card_image_of_injective _ ψ₁.injective, Finset.card_image_of_injective _ ψ₂.injective,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
      exact hlen hc
    have h0 : ∀ F : (Fin (a + b) ↪ Fin N) → (Fin (a' + b') ↪ Fin N) → BivPoly,
        (∑ ψ₁ : Fin (a + b) ↪ Fin N, ∑ ψ₂ : Fin (a' + b') ↪ Fin N,
          if Finset.univ.image ψ₁ = Finset.univ.image ψ₂ then F ψ₁ ψ₂ else (0 : BivPoly)) = 0 := by
      intro F
      apply Finset.sum_eq_zero; intro ψ₁ _
      apply Finset.sum_eq_zero; intro ψ₂ _
      rw [ite_eq_right (hzero ψ₁ ψ₂)]
    rw [h0, mul_zero]

/-- Covariance coefficient `c_j(f_1 ⊗ g_1, f_2 ⊗ g_2)` (`eq:L4`) evaluated directly via `greenInt`! -/
noncomputable def covCoeffSep (f₁ g₁ f₂ g₂ : Polynomial ℚ) (j : ℕ) : ℚ :=
  ∑ x ∈ Finset.range (j + 1), ∑ y ∈ Finset.range (j + 1 - x), ∑ z ∈ Finset.range (j + 1 - x - y),
    let w := j - x - y - z
    (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
      polyInt01 (weightA ^ x * Polynomial.derivative^[x + z] f₁ * Polynomial.derivative^[x + w] f₂ *
        greenInt (z + w) (weightA ^ y * Polynomial.derivative^[y + w] g₁ * Polynomial.derivative^[y + z] g₂))

/-- Separable trinomial covariance expansion helper for `J_N_cov_expansion`. -/
lemma J_N_cov_expansion_sep {N : ℕ} (F₁ G₁ F₂ G₂ : Polynomial ℚ)
    (hd1 : F₁.natDegree + G₁.natDegree ≤ N) (hd2 : F₂.natDegree + G₂.natDegree ≤ N) :
    bivIntTri (formalExp N (fun ω =>
      let i := (Finset.univ.filter (fun t => (ω t).val = 0)).card
      let k := (Finset.univ.filter (fun t => (ω t).val ≤ 1)).card
      Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly F₁ G₁) i k)) *
      Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly F₂ G₂) i k)))) =
    ∑ j ∈ Finset.range (min (F₁.natDegree + G₁.natDegree) (F₂.natDegree + G₂.natDegree) + 1),
      (((N.descFactorial j : ℕ) : ℚ)⁻¹) *
      ∑ x ∈ Finset.range (j + 1), ∑ y ∈ Finset.range (j + 1 - x), ∑ z ∈ Finset.range (j + 1 - x - y),
        let w := j - x - y - z
        (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
          bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[x + z] F₁ * Polynomial.derivative^[x + w] F₂))
                             ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[y + w] G₁ * Polynomial.derivative^[y + z] G₂))) := by
  set m := min (F₁.natDegree + G₁.natDegree) (F₂.natDegree + G₂.natDegree)
  simp_rw [sepPoly_eq_sum_centAvg hd1, sepPoly_eq_sum_centAvg hd2]
  -- Pull the 4 sums `(a, b, a', b')` outside `formalExp N`, apply `formalExp_centAvg_mul`!
  have hpull :
      formalExp N (fun ω =>
        (∑ a ∈ Finset.range (F₁.natDegree + 1), ∑ b ∈ Finset.range (G₁.natDegree + 1),
          Polynomial.C (Polynomial.C (((a.factorial * b.factorial : ℕ) : ℚ)⁻¹)) *
            sepPoly (Polynomial.derivative^[a] F₁) (Polynomial.derivative^[b] G₁) * centAvg N a b ω) *
        (∑ a' ∈ Finset.range (F₂.natDegree + 1), ∑ b' ∈ Finset.range (G₂.natDegree + 1),
          Polynomial.C (Polynomial.C (((a'.factorial * b'.factorial : ℕ) : ℚ)⁻¹)) *
            sepPoly (Polynomial.derivative^[a'] F₂) (Polynomial.derivative^[b'] G₂) * centAvg N a' b' ω)) =
      ∑ a ∈ Finset.range (F₁.natDegree + 1), ∑ b ∈ Finset.range (G₁.natDegree + 1),
        ∑ a' ∈ Finset.range (F₂.natDegree + 1), ∑ b' ∈ Finset.range (G₂.natDegree + 1),
          Polynomial.C (Polynomial.C (((a.factorial * b.factorial : ℕ) : ℚ)⁻¹ *
            ((a'.factorial * b'.factorial : ℕ) : ℚ)⁻¹)) *
          sepPoly (Polynomial.derivative^[a] F₁ * Polynomial.derivative^[a'] F₂)
                  (Polynomial.derivative^[b] G₁ * Polynomial.derivative^[b'] G₂) *
          formalExp N (fun ω => centAvg N a b ω * centAvg N a' b' ω) := by
    unfold formalExp
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hre : ∀ (W c1 s1 z1 c2 s2 z2 : BivPoly),
        W * (c1 * s1 * z1 * (c2 * s2 * z2)) = (c1 * c2) * (s1 * s2) * (W * (z1 * z2)) := fun _ _ _ _ _ _ _ => by ring
    rw [hre, ← map_mul, ← map_mul, sepPoly_mul]
  rw [hpull, bivIntTri_sum]
  simp_rw [bivIntTri_sum]
  have hterm4 : ∀ a ∈ Finset.range (F₁.natDegree + 1), ∀ b ∈ Finset.range (G₁.natDegree + 1),
      ∀ a' ∈ Finset.range (F₂.natDegree + 1), ∀ b' ∈ Finset.range (G₂.natDegree + 1),
      bivIntTri (Polynomial.C (Polynomial.C (((a.factorial * b.factorial : ℕ) : ℚ)⁻¹ *
          ((a'.factorial * b'.factorial : ℕ) : ℚ)⁻¹)) *
        sepPoly (Polynomial.derivative^[a] F₁ * Polynomial.derivative^[a'] F₂)
                (Polynomial.derivative^[b] G₁ * Polynomial.derivative^[b'] G₂) *
        formalExp N (fun ω => centAvg N a b ω * centAvg N a' b' ω)) =
      if a + b = a' + b' then
        (((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹) *
        ∑ x ∈ Finset.range (min a a' + 1),
          if a - x ≤ b' ∧ a' - x ≤ b then
            let z := a - x; let w := a' - x; let y := b - w
            (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
              bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[a] F₁ * Polynomial.derivative^[a'] F₂))
                                 ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[b] G₁ * Polynomial.derivative^[b'] G₂)))
          else 0
      else 0 := by
    intro a ha b hb a' ha' b' hb'
    have ha1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have ha2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
    have hb2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
    rw [formalExp_centAvg_mul (by omega) (by omega)]
    by_cases hlen : a + b = a' + b'
    · rw [ite_eq_left hlen, ite_eq_left hlen]
      have hpull2 :
          Polynomial.C (Polynomial.C (((a.factorial * b.factorial : ℕ) : ℚ)⁻¹ *
            ((a'.factorial * b'.factorial : ℕ) : ℚ)⁻¹)) *
          sepPoly (Polynomial.derivative^[a] F₁ * Polynomial.derivative^[a'] F₂)
                  (Polynomial.derivative^[b] G₁ * Polynomial.derivative^[b'] G₂) *
          (Polynomial.C (Polynomial.C (((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹)) *
            ∑ x ∈ Finset.range (min a a' + 1),
              if a - x ≤ b' ∧ a' - x ≤ b then
                let z := a - x; let w := a' - x; let y := b - w
                Polynomial.C (Polynomial.C (((a.factorial * b.factorial * a'.factorial * b'.factorial : ℕ) : ℚ) /
                  ((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ))) *
                  sepPoly (weightA ^ x * Polynomial.X ^ (z + w)) (weightA ^ y * (1 - Polynomial.X) ^ (z + w))
              else 0) =
          Polynomial.C (Polynomial.C (((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹)) *
            ∑ x ∈ Finset.range (min a a' + 1),
              if a - x ≤ b' ∧ a' - x ≤ b then
                let z := a - x; let w := a' - x; let y := b - w
                Polynomial.C (Polynomial.C (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹)) *
                  sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[a] F₁ * Polynomial.derivative^[a'] F₂))
                          ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[b] G₁ * Polynomial.derivative^[b'] G₂))
              else 0 := by
        have hre : ∀ (A B C : BivPoly), A * (B * C) = B * (A * C) := fun _ _ _ => by ring
        rw [hre]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : a - x ≤ b' ∧ a' - x ≤ b
        · rw [ite_eq_left hx, ite_eq_left hx]
          have hne_ab : ((a.factorial * b.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          have hne_ab' : ((a'.factorial * b'.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          have hne_xyzw : ((x.factorial * (b - (a' - x)).factorial * (a - x).factorial * (a' - x).factorial : ℕ) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by positivity)
          have hsc : (((a.factorial * b.factorial : ℕ) : ℚ)⁻¹ * ((a'.factorial * b'.factorial : ℕ) : ℚ)⁻¹) *
              (((a.factorial * b.factorial * a'.factorial * b'.factorial : ℕ) : ℚ) /
                ((x.factorial * (b - (a' - x)).factorial * (a - x).factorial * (a' - x).factorial : ℕ) : ℚ)) =
              ((x.factorial * (b - (a' - x)).factorial * (a - x).factorial * (a' - x).factorial : ℕ) : ℚ)⁻¹ := by
            have hprod : ((a.factorial * b.factorial * a'.factorial * b'.factorial : ℕ) : ℚ) =
                ((a.factorial * b.factorial : ℕ) : ℚ) * ((a'.factorial * b'.factorial : ℕ) : ℚ) := by
              push_cast; ring
            rw [hprod]; field_simp [hne_ab, hne_ab', hne_xyzw]
          have hmul_sep :
              sepPoly (Polynomial.derivative^[a] F₁ * Polynomial.derivative^[a'] F₂)
                      (Polynomial.derivative^[b] G₁ * Polynomial.derivative^[b'] G₂) *
              sepPoly (weightA ^ x * Polynomial.X ^ ((a - x) + (a' - x)))
                      (weightA ^ (b - (a' - x)) * (1 - Polynomial.X) ^ ((a - x) + (a' - x))) =
              sepPoly (Polynomial.X ^ ((a - x) + (a' - x)) * (weightA ^ x * Polynomial.derivative^[a] F₁ * Polynomial.derivative^[a'] F₂))
                      ((1 - Polynomial.X) ^ ((a - x) + (a' - x)) * (weightA ^ (b - (a' - x)) * Polynomial.derivative^[b] G₁ * Polynomial.derivative^[b'] G₂)) := by
            rw [sepPoly_mul]
            have h4 : ∀ (u v w z : Polynomial ℚ), (u * v) * (w * z) = z * (w * u * v) := fun _ _ _ _ => by ring
            rw [h4, h4]
          have hcomm4 : ∀ (u v w z : BivPoly), (u * v) * (w * z) = (u * w) * (v * z) := fun _ _ _ _ => by ring
          dsimp only
          rw [hcomm4, ← map_mul, ← map_mul, hsc, hmul_sep]
        · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
      rw [hpull2, bivIntTri_smul, bivIntTri_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : a - x ≤ b' ∧ a' - x ≤ b
      · rw [ite_eq_left hx, ite_eq_left hx, bivIntTri_smul]
      · rw [ite_eq_right hx, ite_eq_right hx]; simp [bivIntTri, polyInt0u_zero, polyInt01_zero]
    · rw [ite_eq_right hlen, ite_eq_right hlen, mul_zero]; simp [bivIntTri, polyInt0u_zero, polyInt01_zero]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
      Finset.sum_congr rfl fun a' ha' => Finset.sum_congr rfl fun b' hb' => hterm4 a ha b hb a' ha' b' hb']
  let termXYZW (x y z w : ℕ) : ℚ :=
    (((N.descFactorial (x + y + z + w) : ℕ) : ℚ)⁻¹) *
      (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
      bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[x + z] F₁ * Polynomial.derivative^[x + w] F₂))
                         ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[y + w] G₁ * Polynomial.derivative^[y + z] G₂)))
  have hzero_out : ∀ x y z w : ℕ,
      ¬ (x + z ≤ F₁.natDegree ∧ y + w ≤ G₁.natDegree ∧ x + w ≤ F₂.natDegree ∧ y + z ≤ G₂.natDegree) →
      termXYZW x y z w = 0 := by
    intro x y z w hnot
    dsimp only [termXYZW]
    have h0 : sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[x + z] F₁ * Polynomial.derivative^[x + w] F₂))
                      ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[y + w] G₁ * Polynomial.derivative^[y + z] G₂)) = 0 := by
      have hor : F₁.natDegree < x + z ∨ G₁.natDegree < y + w ∨ F₂.natDegree < x + w ∨ G₂.natDegree < y + z := by omega
      rcases hor with h | h | h | h
      · rw [iterate_derivative_eq_zero_of_natDegree_lt _ F₁ h]; simp [sepPoly]
      · rw [iterate_derivative_eq_zero_of_natDegree_lt _ G₁ h]; simp [sepPoly]
      · rw [iterate_derivative_eq_zero_of_natDegree_lt _ F₂ h]; simp [sepPoly]
      · rw [iterate_derivative_eq_zero_of_natDegree_lt _ G₂ h]; simp [sepPoly]
    rw [h0]; simp [bivIntTri, polyInt0u_zero, polyInt01_zero]
  let S4 : Finset (ℕ × ℕ × ℕ × ℕ) :=
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ (Finset.range (m + 1) ×ˢ Finset.range (m + 1))).map
      ⟨fun p => (p.1.1, p.1.2, p.2.1, p.2.2), fun p q h => by
        rcases p with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases q with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩; simp_all⟩
    |>.filter (fun t => t.1 + t.2.2.1 ≤ F₁.natDegree ∧ t.2.1 + t.2.2.2 ≤ G₁.natDegree ∧
                        t.1 + t.2.2.2 ≤ F₂.natDegree ∧ t.2.1 + t.2.2.1 ≤ G₂.natDegree)
  have hRHS :
      (∑ j ∈ Finset.range (m + 1),
        (((N.descFactorial j : ℕ) : ℚ)⁻¹) *
        ∑ x ∈ Finset.range (j + 1), ∑ y ∈ Finset.range (j + 1 - x), ∑ z ∈ Finset.range (j + 1 - x - y),
          let w := j - x - y - z
          (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
            bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[x + z] F₁ * Polynomial.derivative^[x + w] F₂))
                               ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[y + w] G₁ * Polynomial.derivative^[y + z] G₂)))) =
      ∑ t ∈ S4, termXYZW t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    have hflat :
        (∑ j ∈ Finset.range (m + 1),
          (((N.descFactorial j : ℕ) : ℚ)⁻¹) *
          ∑ x ∈ Finset.range (j + 1), ∑ y ∈ Finset.range (j + 1 - x), ∑ z ∈ Finset.range (j + 1 - x - y),
            let w := j - x - y - z
            (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
              bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[x + z] F₁ * Polynomial.derivative^[x + w] F₂))
                                 ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[y + w] G₁ * Polynomial.derivative^[y + z] G₂)))) =
        ∑ p ∈ ((Finset.range (m + 1)).sigma fun j =>
                ((Finset.range (j + 1)).sigma fun x =>
                  ((Finset.range (j + 1 - x)).sigma fun y => Finset.range (j + 1 - x - y)))),
          termXYZW p.2.1 p.2.2.1 p.2.2.2 (p.1 - p.2.1 - p.2.2.1 - p.2.2.2) := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => ?_
      have hx' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hy' : y < j + 1 - x := Finset.mem_range.mp hy
      have hz' : z < j + 1 - x - y := Finset.mem_range.mp hz
      dsimp only [termXYZW]
      rw [show x + y + z + (j - x - y - z) = j by omega, ← mul_assoc]
    rw [hflat]
    let Sig := ((Finset.range (m + 1)).sigma fun j =>
      ((Finset.range (j + 1)).sigma fun x =>
        ((Finset.range (j + 1 - x)).sigma fun y => Finset.range (j + 1 - x - y))))
    let Pcond (p : Σ j : ℕ, Σ x : ℕ, Σ y : ℕ, ℕ) : Prop :=
      p.2.1 + p.2.2.2 ≤ F₁.natDegree ∧
      p.2.2.1 + (p.1 - p.2.1 - p.2.2.1 - p.2.2.2) ≤ G₁.natDegree ∧
      p.2.1 + (p.1 - p.2.1 - p.2.2.1 - p.2.2.2) ≤ F₂.natDegree ∧
      p.2.2.1 + p.2.2.2 ≤ G₂.natDegree
    have hfilt_eq :
        (∑ p ∈ Sig, termXYZW p.2.1 p.2.2.1 p.2.2.2 (p.1 - p.2.1 - p.2.2.1 - p.2.2.2)) =
        ∑ p ∈ Sig.filter Pcond, termXYZW p.2.1 p.2.2.1 p.2.2.2 (p.1 - p.2.1 - p.2.2.1 - p.2.2.2) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p hp hnot
      have hnc : ¬ Pcond p := fun hc => hnot (Finset.mem_filter.mpr ⟨hp, hc⟩)
      exact hzero_out _ _ _ _ hnc
    rw [hfilt_eq]
    symm
    refine Finset.sum_bij (fun t _ => ⟨t.1 + t.2.1 + t.2.2.1 + t.2.2.2, ⟨t.1, ⟨t.2.1, t.2.2.1⟩⟩⟩) ?_ ?_ ?_ ?_
    · intro ⟨x, y, z, w⟩ ht
      have hc := (Finset.mem_filter.mp ht).2
      dsimp only at hc
      have hj : x + y + z + w ≤ m := le_min (by omega) (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩⟩⟩, ?_⟩
      dsimp only [Pcond]
      rw [show x + y + z + w - x - y - z = w by omega]; exact hc
    · intro ⟨x₁, y₁, z₁, w₁⟩ _ ⟨x₂, y₂, z₂, w₂⟩ _ heq
      dsimp only at heq
      have h1 : x₁ + y₁ + z₁ + w₁ = x₂ + y₂ + z₂ + w₂ := congrArg Sigma.fst heq
      have h2 : (⟨x₁, ⟨y₁, z₁⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) = ⟨x₂, ⟨y₂, z₂⟩⟩ :=
        congrArg (fun p : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ => p.2) heq
      have hx : x₁ = x₂ := congrArg Sigma.fst h2
      have h3 : (⟨y₁, z₁⟩ : Σ _ : ℕ, ℕ) = ⟨y₂, z₂⟩ :=
        congrArg (fun p : Σ _ : ℕ, Σ _ : ℕ, ℕ => p.2) h2
      have hy : y₁ = y₂ := congrArg Sigma.fst h3
      have hz : z₁ = z₂ := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h3
      have hw : w₁ = w₂ := by omega
      exact Prod.ext hx (Prod.ext hy (Prod.ext hz hw))
    · intro ⟨j, ⟨x, ⟨y, z⟩⟩⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hsig, hpc⟩
      rcases Finset.mem_sigma.mp hsig with ⟨hj, hp1⟩
      rcases Finset.mem_sigma.mp hp1 with ⟨hx, hp2⟩
      rcases Finset.mem_sigma.mp hp2 with ⟨hy, hz⟩
      dsimp only [Pcond] at hpc hj hx hy hz
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hx' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hy' : y < j + 1 - x := Finset.mem_range.mp hy
      have hz' : z < j + 1 - x - y := Finset.mem_range.mp hz
      let w := j - x - y - z
      have hsum_j : x + y + z + w = j := by omega
      refine ⟨(x, y, z, w), Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨((x, y), (z, w)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only [w]; omega), Finset.mem_range.mpr (by dsimp only [w]; omega)⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only [w]; omega), Finset.mem_range.mpr (by dsimp only [w]; omega)⟩⟩, rfl⟩, hpc⟩, ?_⟩
      exact Sigma.ext hsum_j (heq_of_eq rfl)
    · intro ⟨x, y, z, w⟩ _
      dsimp only; rw [show x + y + z + w - x - y - z = w by omega]
  rw [hRHS]
  let Big5 := ((Finset.range (F₁.natDegree + 1) ×ˢ Finset.range (G₁.natDegree + 1)) ×ˢ
      (Finset.range (F₂.natDegree + 1) ×ˢ Finset.range (G₂.natDegree + 1))).sigma fun ab =>
    Finset.range (min ab.1.1 ab.2.1 + 1)
  have hflatL :
      (∑ a ∈ Finset.range (F₁.natDegree + 1), ∑ b ∈ Finset.range (G₁.natDegree + 1),
        ∑ a' ∈ Finset.range (F₂.natDegree + 1), ∑ b' ∈ Finset.range (G₂.natDegree + 1),
          if a + b = a' + b' then
            (((N.descFactorial (a + b) : ℕ) : ℚ)⁻¹) *
            ∑ x ∈ Finset.range (min a a' + 1),
              if a - x ≤ b' ∧ a' - x ≤ b then
                let z := a - x; let w := a' - x; let y := b - w
                (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
                  bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[a] F₁ * Polynomial.derivative^[a'] F₂))
                                     ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[b] G₁ * Polynomial.derivative^[b'] G₂)))
              else 0
          else 0) =
      ∑ q ∈ Big5.filter (fun q => q.1.1.1 + q.1.1.2 = q.1.2.1 + q.1.2.2 ∧
          q.1.1.1 - q.2 ≤ q.1.2.2 ∧ q.1.2.1 - q.2 ≤ q.1.1.2),
        let a := q.1.1.1; let b := q.1.1.2; let a' := q.1.2.1; let x := q.2
        let z := a - x; let w := a' - x; let y := b - w
        termXYZW x y z w := by
    have hpush : ∀ ab : (ℕ × ℕ) × (ℕ × ℕ),
        (if ab.1.1 + ab.1.2 = ab.2.1 + ab.2.2 then
          (((N.descFactorial (ab.1.1 + ab.1.2) : ℕ) : ℚ)⁻¹) *
          ∑ x ∈ Finset.range (min ab.1.1 ab.2.1 + 1),
            if ab.1.1 - x ≤ ab.2.2 ∧ ab.2.1 - x ≤ ab.1.2 then
              let z := ab.1.1 - x; let w := ab.2.1 - x; let y := ab.1.2 - w
              (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
                bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[ab.1.1] F₁ * Polynomial.derivative^[ab.2.1] F₂))
                                   ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[ab.1.2] G₁ * Polynomial.derivative^[ab.2.2] G₂)))
            else 0
        else 0) =
        ∑ x ∈ Finset.range (min ab.1.1 ab.2.1 + 1),
          if ab.1.1 + ab.1.2 = ab.2.1 + ab.2.2 ∧ ab.1.1 - x ≤ ab.2.2 ∧ ab.2.1 - x ≤ ab.1.2 then
            termXYZW x (ab.1.2 - (ab.2.1 - x)) (ab.1.1 - x) (ab.2.1 - x)
          else 0 := by
      intro ⟨⟨a, b⟩, ⟨a', b'⟩⟩
      by_cases hlen : a + b = a' + b'
      · rw [ite_eq_left hlen, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x ≤ a ∧ x ≤ a' := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
        by_cases hsub : a - x ≤ b' ∧ a' - x ≤ b
        · rw [ite_eq_left hsub, ite_eq_left ⟨hlen, hsub⟩]
          dsimp only [termXYZW]
          rw [show x + (b - (a' - x)) + (a - x) + (a' - x) = a + b by omega,
              show x + (a - x) = a by omega, show x + (a' - x) = a' by omega,
              show (b - (a' - x)) + (a' - x) = b by omega, show (b - (a' - x)) + (a - x) = b' by omega, ← mul_assoc]
        · rw [ite_eq_right hsub, ite_eq_right (fun hm => hsub hm.2), mul_zero]
      · rw [ite_eq_right hlen]; symm; apply Finset.sum_eq_zero; intro x _; rw [ite_eq_right (fun hm => hlen hm.1)]
    have hre :
        (∑ p ∈ (Finset.range (F₁.natDegree + 1) ×ˢ Finset.range (G₁.natDegree + 1)) ×ˢ
            (Finset.range (F₂.natDegree + 1) ×ˢ Finset.range (G₂.natDegree + 1)),
          if p.1.1 + p.1.2 = p.2.1 + p.2.2 then
            (((N.descFactorial (p.1.1 + p.1.2) : ℕ) : ℚ)⁻¹) *
            ∑ x ∈ Finset.range (min p.1.1 p.2.1 + 1),
              if p.1.1 - x ≤ p.2.2 ∧ p.2.1 - x ≤ p.1.2 then
                let z := p.1.1 - x; let w := p.2.1 - x; let y := p.1.2 - w
                (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
                  bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[p.1.1] F₁ * Polynomial.derivative^[p.2.1] F₂))
                                     ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[p.1.2] G₁ * Polynomial.derivative^[p.2.2] G₂)))
              else 0
          else 0) =
        ∑ q ∈ Big5,
          if q.1.1.1 + q.1.1.2 = q.1.2.1 + q.1.2.2 ∧ q.1.1.1 - q.2 ≤ q.1.2.2 ∧ q.1.2.1 - q.2 ≤ q.1.1.2 then
            termXYZW q.2 (q.1.1.2 - (q.1.2.1 - q.2)) (q.1.1.1 - q.2) (q.1.2.1 - q.2)
          else 0 := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun ab _ => hpush ab
    have hord :
        (∑ x ∈ Finset.range (F₁.natDegree + 1) ×ˢ Finset.range (G₁.natDegree + 1),
          ∑ y ∈ Finset.range (F₂.natDegree + 1) ×ˢ Finset.range (G₂.natDegree + 1),
            if x.1 + x.2 = y.1 + y.2 then
              (((N.descFactorial (x.1 + x.2) : ℕ) : ℚ)⁻¹) *
              ∑ z ∈ Finset.range (min x.1 y.1 + 1),
                if x.1 - z ≤ y.2 ∧ y.1 - z ≤ x.2 then
                  let z' := x.1 - z; let w := y.1 - z; let y' := x.2 - w
                  (((z.factorial * y'.factorial * z'.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
                    bivIntTri (sepPoly (Polynomial.X ^ (z' + w) * (weightA ^ z * Polynomial.derivative^[x.1] F₁ * Polynomial.derivative^[y.1] F₂))
                                       ((1 - Polynomial.X) ^ (z' + w) * (weightA ^ y' * Polynomial.derivative^[x.2] G₁ * Polynomial.derivative^[y.2] G₂)))
                else 0
            else 0) =
        ∑ q ∈ Big5.filter (fun q => q.1.1.1 + q.1.1.2 = q.1.2.1 + q.1.2.2 ∧
            q.1.1.1 - q.2 ≤ q.1.2.2 ∧ q.1.2.1 - q.2 ≤ q.1.1.2),
          termXYZW q.2 (q.1.1.2 - (q.1.2.1 - q.2)) (q.1.1.1 - q.2) (q.1.2.1 - q.2) := by
      rw [← Finset.sum_product', hre, ← Finset.sum_filter]
    rw [← hord]
    symm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_product ..
  rw [hflatL]
  refine Finset.sum_bij (fun q _ => (q.2, q.1.1.2 - (q.1.2.1 - q.2), q.1.1.1 - q.2, q.1.2.1 - q.2)) ?_ ?_ ?_ ?_
  · intro ⟨⟨⟨a, b⟩, ⟨a', b'⟩⟩, x⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hsig, hlen, hs1, hs2⟩
    rcases Finset.mem_sigma.mp hsig with ⟨hprod, hx⟩
    rcases Finset.mem_product.mp hprod with ⟨hab1, hab2⟩
    rcases Finset.mem_product.mp hab1 with ⟨ha, hb⟩
    rcases Finset.mem_product.mp hab2 with ⟨ha', hb'⟩
    dsimp only at hlen hs1 hs2 ha hb ha' hb' hx
    have ha1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have ha2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
    have hb2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
    have hx' : x ≤ a ∧ x ≤ a' := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
    have hab_le_m : a + b ≤ m := le_min (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨((x, b - (a' - x)), (a - x, a' - x)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩⟩, rfl⟩, ?_⟩
    dsimp only; omega
  · intro ⟨⟨⟨a1, b1⟩, ⟨a1', b1'⟩⟩, x1⟩ h1 ⟨⟨⟨a2, b2⟩, ⟨a2', b2'⟩⟩, x2⟩ h2 heq
    rcases Finset.mem_filter.mp h1 with ⟨hsig1, hl1, hs11, hs12⟩
    rcases Finset.mem_filter.mp h2 with ⟨hsig2, hl2, hs21, hs22⟩
    dsimp only at hl1 hs11 hs12 hl2 hs21 hs22 heq
    have hx1' : x1 ≤ a1 ∧ x1 ≤ a1' := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hsig1).2))
    have hx2' : x2 ≤ a2 ∧ x2 ≤ a2' := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hsig2).2))
    have ex : x1 = x2 := congrArg Prod.fst heq
    have ey : b1 - (a1' - x1) = b2 - (a2' - x2) := congrArg (fun p => p.2.1) heq
    have ez : a1 - x1 = a2 - x2 := congrArg (fun p => p.2.2.1) heq
    have ew : a1' - x1 = a2' - x2 := congrArg (fun p => p.2.2.2) heq
    have ea1 : a1 = a2 := by omega
    have eb1 : b1 = b2 := by omega
    have ea2 : a1' = a2' := by omega
    have eb2 : b1' = b2' := by omega
    have e_ab : ((a1, b1), (a1', b1')) = ((a2, b2), (a2', b2')) :=
      Prod.ext (Prod.ext ea1 eb1) (Prod.ext ea2 eb2)
    exact Sigma.ext e_ab (heq_of_eq ex)
  · intro ⟨x, y, z, w⟩ ht
    have hc := (Finset.mem_filter.mp ht).2
    dsimp only at hc
    have hxmin : x < min (x + z) (x + w) + 1 := by
      have : x ≤ min (x + z) (x + w) := le_min (by omega) (by omega); omega
    refine ⟨⟨((x + z, y + w), (x + w, y + z)), x⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩⟩,
        Finset.mem_range.mpr hxmin⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    dsimp only; exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  · intro _ _; rfl

/-- **Covariance Expansion (`eq:L4`)**: For separable polynomials `f₁(u) g₁(v)` and `f₂(u) g₂(v)` of
total degrees `≤ N`, with `m = min (deg f₁ + deg g₁) (deg f₂ + deg g₂)`:
`J_N(f₁ ⊗ g₁, f₂ ⊗ g₂) = (∫ f₁ f₂)(∫ g₁ g₂) + ∑_{j = 1}^m c_j / (N)_j`! -/
theorem J_N_cov_expansion {N : ℕ} (f₁ g₁ f₂ g₂ : Polynomial ℚ)
    (h1 : f₁.natDegree + g₁.natDegree ≤ N) (h2 : f₂.natDegree + g₂.natDegree ≤ N) :
    J_N N (sepPoly f₁ g₁) (sepPoly f₂ g₂) =
      polyInt01 (f₁ * f₂) * polyInt01 (g₁ * g₂) +
      ∑ j ∈ Finset.Icc 1 (min (f₁.natDegree + g₁.natDegree) (f₂.natDegree + g₂.natDegree)),
        covCoeffSep f₁ g₁ f₂ g₂ j / ((N.descFactorial j : ℕ) : ℚ) := by
  -- Step 1: Express `J_N` as `bivIntTri (formalExp N (P * Q)) + bivIntTri (formalExp N (P^swap * Q^swap))`!
  have hJ_tri : ∀ (P Q : BivPoly),
      (1 / (2 * (((N + 2).choose 2 : ℕ) : ℚ))) *
        ∑ ik ∈ simplexIdx N, bernsteinCoeffQ N P ik.1 ik.2 * bernsteinCoeffQ N Q ik.1 ik.2 =
      bivIntTri (formalExp N (fun ω =>
        let i := (Finset.univ.filter (fun t => (ω t).val = 0)).card
        let k := (Finset.univ.filter (fun t => (ω t).val ≤ 1)).card
        Polynomial.C (Polynomial.C (bernsteinCoeffQ N P i k)) *
        Polynomial.C (Polynomial.C (bernsteinCoeffQ N Q i k)))) := by
    intro P Q
    have hmul : ∀ ω : Fin N → Fin 3,
        let i := (Finset.univ.filter (fun t => (ω t).val = 0)).card
        let k := (Finset.univ.filter (fun t => (ω t).val ≤ 1)).card
        Polynomial.C (Polynomial.C (bernsteinCoeffQ N P i k)) *
        Polynomial.C (Polynomial.C (bernsteinCoeffQ N Q i k)) =
        Polynomial.C (Polynomial.C (bernsteinCoeffQ N P i k * bernsteinCoeffQ N Q i k)) := by
      intro ω; dsimp only; rw [← map_mul, ← map_mul]
    simp_rw [hmul]
    rw [formalExp_of_counts N (fun i k => bernsteinCoeffQ N P i k * bernsteinCoeffQ N Q i k),
        bivIntTri_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨i, k⟩ hik => ?_
    rcases Finset.mem_filter.mp hik with ⟨hprod, hik'⟩
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hprod).2)
    rw [bivIntTri_smul, bivIntTri_bernBasisPoly hik' hkN]
    have hch2 : 2 * (N + 2).choose 2 = (N + 2) * (N + 1) := by
      have := Nat.choose_two_right (N + 2)
      rw [show N + 2 - 1 = N + 1 by omega] at this
      have heven : 2 ∣ (N + 2) * (N + 1) := Nat.even_mul_pred_self (N + 2) |>.two_dvd
      have := Nat.mul_div_cancel' heven
      linarith
    have hch2Q : (2 : ℚ) * (((N + 2).choose 2 : ℕ) : ℚ) = (((N + 2) * (N + 1) : ℕ) : ℚ) := by
      exact_mod_cast hch2
    rw [hch2Q]; ring
  -- Step 2: Combine `sepPoly f₁ g₁, sepPoly f₂ g₂` and its swap `sepPoly g₁ f₁, sepPoly g₂ f₂`!
  unfold J_N
  rw [Finset.sum_add_distrib, mul_add, hJ_tri, hJ_tri, swapBiv_sepPoly, swapBiv_sepPoly,
      J_N_cov_expansion_sep f₁ g₁ f₂ g₂ h1 h2, J_N_cov_expansion_sep g₁ f₁ g₂ f₂ (by omega) (by omega)]
  have hmin : min (g₁.natDegree + f₁.natDegree) (g₂.natDegree + f₂.natDegree) =
      min (f₁.natDegree + g₁.natDegree) (f₂.natDegree + g₂.natDegree) := by omega
  rw [hmin, ← Finset.sum_add_distrib]
  set m := min (f₁.natDegree + g₁.natDegree) (f₂.natDegree + g₂.natDegree)
  -- Split `j = 0` from `j ∈ Icc 1 m`!
  have hrange : ∀ F : ℕ → ℚ, (∑ j ∈ Finset.range (m + 1), F j) = F 0 + ∑ j ∈ Finset.Icc 1 m, F j := by
    intro F
    rw [Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1', h2'⟩
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hrange]
  congr 1
  · -- `j = 0` term equals `polyInt01 (f₁ * f₂) * polyInt01 (g₁ * g₂)`!
    simp only [Nat.descFactorial_zero, Nat.cast_one, inv_one, one_mul, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, Nat.factorial_zero, mul_one, pow_zero, Function.iterate_zero, id_eq]
    exact bivIntTri_add_swap_sepPoly (f₁ * f₂) (g₁ * g₂)
  · -- Each `j ∈ Icc 1 m` term pairs `(x, y, z, w)` in the first sum with `(y, x, w, z)` in the second sum!
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, div_eq_inv_mul]
    congr 1
    -- Reindex the second sum by `(x, y, z) ↦ (y, x, j - x - y - z)` (swapping `x ↔ y` and `z ↔ w`)!
    have hreidx2 :
        (∑ x ∈ Finset.range (j + 1), ∑ y ∈ Finset.range (j + 1 - x), ∑ z ∈ Finset.range (j + 1 - x - y),
          let w := j - x - y - z
          (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
            bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ x * Polynomial.derivative^[x + z] g₁ * Polynomial.derivative^[x + w] g₂))
                               ((1 - Polynomial.X) ^ (z + w) * (weightA ^ y * Polynomial.derivative^[y + w] f₁ * Polynomial.derivative^[y + z] f₂)))) =
        ∑ x ∈ Finset.range (j + 1), ∑ y ∈ Finset.range (j + 1 - x), ∑ z ∈ Finset.range (j + 1 - x - y),
          let w := j - x - y - z
          (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
            bivIntTri (sepPoly (Polynomial.X ^ (z + w) * (weightA ^ y * Polynomial.derivative^[y + w] g₁ * Polynomial.derivative^[y + z] g₂))
                               ((1 - Polynomial.X) ^ (z + w) * (weightA ^ x * Polynomial.derivative^[x + z] f₁ * Polynomial.derivative^[x + w] f₂))) := by
      let S3 := (Finset.range (j + 1)).sigma fun x =>
        (Finset.range (j + 1 - x)).sigma fun y => Finset.range (j + 1 - x - y)
      have hfl : ∀ F : ℕ → ℕ → ℕ → ℚ,
          (∑ x ∈ Finset.range (j + 1), ∑ y ∈ Finset.range (j + 1 - x), ∑ z ∈ Finset.range (j + 1 - x - y), F x y z) =
          ∑ p ∈ S3, F p.1 p.2.1 p.2.2 := by
        intro F; symm; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_sigma ..
      rw [hfl, hfl]
      refine Finset.sum_bij (fun p _ => ⟨p.2.1, ⟨p.1, j - p.1 - p.2.1 - p.2.2⟩⟩) ?_ ?_ ?_ ?_
      · intro ⟨x, ⟨y, z⟩⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hx, hp1⟩
        rcases Finset.mem_sigma.mp hp1 with ⟨hy, hz⟩
        dsimp only at hx hy hz
        have hx' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have hy' : y < j + 1 - x := Finset.mem_range.mp hy
        have hz' : z < j + 1 - x - y := Finset.mem_range.mp hz
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩⟩
      · intro ⟨x1, ⟨y1, z1⟩⟩ h1 ⟨x2, ⟨y2, z2⟩⟩ h2 heq
        rcases Finset.mem_sigma.mp h1 with ⟨hx1, h1'⟩; rcases Finset.mem_sigma.mp h1' with ⟨hy1, hz1⟩
        rcases Finset.mem_sigma.mp h2 with ⟨hx2, h2'⟩; rcases Finset.mem_sigma.mp h2' with ⟨hy2, hz2⟩
        dsimp only at hx1 hy1 hz1 hx2 hy2 hz2 heq
        have hx1' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
        have hy1' : y1 < j + 1 - x1 := Finset.mem_range.mp hy1
        have hz1' : z1 < j + 1 - x1 - y1 := Finset.mem_range.mp hz1
        have hx2' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx2)
        have hy2' : y2 < j + 1 - x2 := Finset.mem_range.mp hy2
        have hz2' : z2 < j + 1 - x2 - y2 := Finset.mem_range.mp hz2
        have ey : y1 = y2 := congrArg Sigma.fst heq
        have hrest : (⟨x1, j - x1 - y1 - z1⟩ : Σ _ : ℕ, ℕ) = ⟨x2, j - x2 - y2 - z2⟩ :=
          congrArg (fun p : Σ _ : ℕ, Σ _ : ℕ, ℕ => p.2) heq
        have ex : x1 = x2 := congrArg Sigma.fst hrest
        have ew : j - x1 - y1 - z1 = j - x2 - y2 - z2 :=
          congrArg (fun p : Σ _ : ℕ, ℕ => p.2) hrest
        have ez : z1 = z2 := by omega
        exact Sigma.ext ex (heq_of_eq (Sigma.ext ey (heq_of_eq ez)))
      · intro ⟨x, ⟨y, z⟩⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hx, hp1⟩
        rcases Finset.mem_sigma.mp hp1 with ⟨hy, hz⟩
        dsimp only at hx hy hz
        have hx' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have hy' : y < j + 1 - x := Finset.mem_range.mp hy
        have hz' : z < j + 1 - x - y := Finset.mem_range.mp hz
        refine ⟨⟨y, ⟨x, j - x - y - z⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩⟩, ?_⟩
        exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (by dsimp only; omega))))
      · intro ⟨x, ⟨y, z⟩⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hx, hp1⟩
        rcases Finset.mem_sigma.mp hp1 with ⟨hy, hz⟩
        dsimp only at hx hy hz
        have hx' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have hy' : y < j + 1 - x := Finset.mem_range.mp hy
        have hz' : z < j + 1 - x - y := Finset.mem_range.mp hz
        dsimp only
        have ew : j - y - x - (j - x - y - z) = z := by omega
        have ezw : (j - x - y - z) + z = z + (j - x - y - z) := add_comm _ _
        have efact : x.factorial * y.factorial * z.factorial * (j - x - y - z).factorial =
            y.factorial * x.factorial * (j - x - y - z).factorial * z.factorial := by ring
        rw [ew, ezw, efact]
    rw [hreidx2]
    unfold covCoeffSep
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_add, bivIntTri_greenInt_add_swap]

/-! ## Section 5: Lemma 8 (`lem_anchor_pos`, `eq:L6`) -/

/-- Exact formula for `c_1` in Lemma 8:
`polyInt01 (weightA * L_p' * L_r * L_s') = (1 / 2) * (p(p+1) + s(s+1) - r(r+1)) * polyInt01 (L_p * L_r * L_s)`. -/
lemma polyInt01_weightA_deriv_triple (p r s : ℕ) :
    polyInt01 (weightA * Polynomial.derivative (shiftLeg p) * shiftLeg r * Polynomial.derivative (shiftLeg s)) =
    (((p * (p + 1) + s * (s + 1) : ℕ) : ℚ) - ((r * (r + 1) : ℕ) : ℚ)) / 2 *
      polyInt01 (shiftLeg p * shiftLeg r * shiftLeg s) := by
  -- From `shiftLeg_ode`: `(weightA * L_n')' = -n(n+1) * L_n`, integrate by parts against the other two!
  have hibp : ∀ a b c : ℕ,
      polyInt01 (weightA * Polynomial.derivative (shiftLeg a) * Polynomial.derivative (shiftLeg b) * shiftLeg c) +
      polyInt01 (weightA * Polynomial.derivative (shiftLeg a) * shiftLeg b * Polynomial.derivative (shiftLeg c)) =
      ((a * (a + 1) : ℕ) : ℚ) * polyInt01 (shiftLeg a * shiftLeg b * shiftLeg c) := by
    intro a b c
    have h1 := polyInt01_ibp (weightA * Polynomial.derivative (shiftLeg a)) (shiftLeg b * shiftLeg c)
    have hA0 : (weightA * Polynomial.derivative (shiftLeg a)).eval 0 = 0 := by simp [weightA]
    have hA1 : (weightA * Polynomial.derivative (shiftLeg a)).eval 1 = 0 := by simp [weightA]
    have he0 : ((weightA * Polynomial.derivative (shiftLeg a)) * (shiftLeg b * shiftLeg c)).eval 0 = 0 := by
      rw [Polynomial.eval_mul, hA0, zero_mul]
    have he1 : ((weightA * Polynomial.derivative (shiftLeg a)) * (shiftLeg b * shiftLeg c)).eval 1 = 0 := by
      rw [Polynomial.eval_mul, hA1, zero_mul]
    rw [he0, he1, sub_self, shiftLeg_ode a, Polynomial.derivative_mul] at h1
    have hlhs :
        polyInt01 (Polynomial.C (-((a * (a + 1) : ℕ) : ℚ)) * shiftLeg a * (shiftLeg b * shiftLeg c)) =
        -((a * (a + 1) : ℕ) : ℚ) * polyInt01 (shiftLeg a * shiftLeg b * shiftLeg c) := by
      have hre : ∀ (K A B C : Polynomial ℚ), K * A * (B * C) = K * (A * B * C) := fun _ _ _ _ => by ring
      rw [hre, polyInt01_C_mul]
    have hrhs :
        polyInt01 (weightA * Polynomial.derivative (shiftLeg a) *
          (Polynomial.derivative (shiftLeg b) * shiftLeg c + shiftLeg b * Polynomial.derivative (shiftLeg c))) =
        polyInt01 (weightA * Polynomial.derivative (shiftLeg a) * Polynomial.derivative (shiftLeg b) * shiftLeg c) +
        polyInt01 (weightA * Polynomial.derivative (shiftLeg a) * shiftLeg b * Polynomial.derivative (shiftLeg c)) := by
      have hre : ∀ (W A' B B' C C' : Polynomial ℚ),
          W * A' * (B' * C + B * C') = W * A' * B' * C + W * A' * B * C' := fun _ _ _ _ _ _ => by ring
      rw [hre, polyInt01_add]
    rw [hlhs, hrhs] at h1
    linarith
  have hp := hibp p r s
  have hs := hibp s p r
  have hr := hibp r p s
  have h3 : ∀ (A B C : Polynomial ℚ), C * A * B = A * B * C := fun _ _ _ => by ring
  have h3' : ∀ (A B C : Polynomial ℚ), B * A * C = A * B * C := fun _ _ _ => by ring
  have h4a : ∀ (W A B C : Polynomial ℚ), W * C * A * B = W * A * B * C := fun _ _ _ _ => by ring
  have h4b : ∀ (W A B C : Polynomial ℚ), W * C * A * B = W * B * A * C := fun _ _ _ _ => by ring
  have h4c : ∀ (W A B C : Polynomial ℚ), W * B * A * C = W * A * B * C := fun _ _ _ _ => by ring
  rw [h3 (shiftLeg p) (shiftLeg r) (shiftLeg s),
      h4a weightA (Polynomial.derivative (shiftLeg p)) (shiftLeg r) (Polynomial.derivative (shiftLeg s)),
      h4b weightA (shiftLeg p) (Polynomial.derivative (shiftLeg r)) (Polynomial.derivative (shiftLeg s))] at hs
  rw [h3' (shiftLeg p) (shiftLeg r) (shiftLeg s),
      h4c weightA (Polynomial.derivative (shiftLeg p)) (Polynomial.derivative (shiftLeg r)) (shiftLeg s)] at hr
  push_cast at hp hs hr ⊢
  linarith

/-- Self-adjoint form of the iterated Legendre ODE (`shiftLeg_ode_iter`):
`(A^{t+1} L_p^{(t+1)})' = -(p(p+1) - t(t+1)) A^t L_p^{(t)}`. -/
lemma deriv_weightA_pow_shiftLeg_deriv (p t : ℕ) :
    Polynomial.derivative (weightA ^ (t + 1) * Polynomial.derivative^[t + 1] (shiftLeg p)) =
      -(Polynomial.C (((p * (p + 1) : ℕ) : ℚ) - ((t * (t + 1) : ℕ) : ℚ)) *
        weightA ^ t * Polynomial.derivative^[t] (shiftLeg p)) := by
  have hdA : Polynomial.derivative weightA = 1 - 2 * Polynomial.X := by
    unfold weightA; simp [Polynomial.derivative_mul, Polynomial.derivative_sub]; ring
  have hdApow : Polynomial.derivative (weightA ^ (t + 1)) =
      Polynomial.C ((t + 1 : ℕ) : ℚ) * weightA ^ t * (1 - 2 * Polynomial.X) := by
    rw [Polynomial.derivative_pow, hdA]; simp
  have hode := shiftLeg_ode_iter p t
  have hcast : ((((p * (p + 1) : ℤ) - (t * (t + 1) : ℤ) : ℤ) : ℚ)) =
      ((p * (p + 1) : ℕ) : ℚ) - ((t * (t + 1) : ℕ) : ℚ) := by push_cast; ring
  rw [hcast] at hode
  rw [Polynomial.derivative_mul, hdApow, ← Function.iterate_succ_apply' Polynomial.derivative (t + 1)]
  have hpow : weightA ^ (t + 1) = weightA ^ t * weightA := pow_succ weightA t
  rw [hpow]
  have hm := congrArg (fun Q => weightA ^ t * Q) hode
  simp only [mul_zero] at hm
  linear_combination hm

/-- **Lemma 8 (`lem:anchor`, `eq:L6`)**: For `p ≥ 2`, `1 ≤ s ≤ p`, and `r = p` (if `s` even) or
`r = p - 1` (if `s` odd), `J_N(L_p(u), L_r(u) L_s(v)) > 0` for every `N ≥ max p (r + s)`! -/
theorem lem_anchor_pos {p s N : ℕ} (hp : 2 ≤ p) (hs1 : 1 ≤ s) (hsp : s ≤ p)
    (r : ℕ) (hr_def : r = if Even s then p else p - 1)
    (hN : max p (r + s) ≤ N) :
    0 < J_N N (sepPoly (shiftLeg p) (shiftLeg 0)) (sepPoly (shiftLeg r) (shiftLeg s)) := by
  have hdeg1 : (shiftLeg p).natDegree + (shiftLeg 0).natDegree ≤ N := by
    rw [shiftLeg_natDegree, shiftLeg_natDegree]; omega
  have hdeg2 : (shiftLeg r).natDegree + (shiftLeg s).natDegree ≤ N := by
    rw [shiftLeg_natDegree, shiftLeg_natDegree]; omega
  rw [J_N_cov_expansion _ _ _ _ hdeg1 hdeg2]
  have hmin : min ((shiftLeg p).natDegree + (shiftLeg 0).natDegree) ((shiftLeg r).natDegree + (shiftLeg s).natDegree) = p := by
    rw [shiftLeg_natDegree, shiftLeg_natDegree, shiftLeg_natDegree, shiftLeg_natDegree]
    by_cases hev : Even s
    · rw [hr_def, ite_eq_left hev]; omega
    · rw [hr_def, ite_eq_right hev]; omega
  rw [hmin]
  -- `j = 0` term vanishes since `polyInt01 (L_0 * L_s) = 0` for `s ≥ 1`!
  have h0 : polyInt01 (shiftLeg 0 * shiftLeg s) = 0 := by
    rw [polyInt01_shiftLeg_orth]; simp [show (0 : ℕ) ≠ s by omega]
  rw [h0, mul_zero, zero_add]
  -- Define `c1 = (1 / (s(s+1))) * polyInt01 (weightA * L_p' * L_r * L_s') > 0`!
  let c1 : ℚ := (((s * (s + 1) : ℕ) : ℚ)⁻¹) *
    polyInt01 (weightA * Polynomial.derivative (shiftLeg p) * shiftLeg r * Polynomial.derivative (shiftLeg s))
  have hc1_pos : 0 < c1 := by
    dsimp only [c1]
    rw [polyInt01_weightA_deriv_triple]
    have htrip_pos : 0 < polyInt01 (shiftLeg p * shiftLeg r * shiftLeg s) := by
      apply polyInt01_shiftLeg_triple_pos p r s
      · by_cases hev : Even s
        · rw [hr_def, ite_eq_left hev]; rcases hev with ⟨t, ht⟩; omega
        · rw [hr_def, ite_eq_right hev]
          have hodd : s % 2 = 1 := by
            rcases Nat.even_or_odd s with he | ⟨t, ht⟩
            · exact absurd he hev
            · omega
          omega
      · by_cases hev : Even s
        · rw [hr_def, ite_eq_left hev]; omega
        · rw [hr_def, ite_eq_right hev]; omega
      · by_cases hev : Even s
        · rw [hr_def, ite_eq_left hev]; omega
        · rw [hr_def, ite_eq_right hev]; omega
      · by_cases hev : Even s
        · rw [hr_def, ite_eq_left hev]; omega
        · rw [hr_def, ite_eq_right hev]; omega
    have hlin_pos : (0 : ℚ) < (((p * (p + 1) + s * (s + 1) : ℕ) : ℚ) - ((r * (r + 1) : ℕ) : ℚ)) / 2 := by
      have hnat : r * (r + 1) < p * (p + 1) + s * (s + 1) := by
        have hr_le : r ≤ p := by by_cases hev : Even s <;> simp [hr_def, hev]
        have h1 : r * (r + 1) ≤ p * (p + 1) := Nat.mul_le_mul hr_le (by omega)
        have h2 : 0 < s * (s + 1) := by positivity
        omega
      have hq : ((r * (r + 1) : ℕ) : ℚ) < ((p * (p + 1) + s * (s + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
      linarith
    have hs_pos : (0 : ℚ) < ((s * (s + 1) : ℕ) : ℚ)⁻¹ := by positivity
    positivity
  -- Show `covCoeffSep (L_p) (L_0) (L_r) (L_s) j = c1 / (j - 1)! * ∏_{i=1}^{j-1} (p(p+1) - i(i+1))` (`eq:L6`)!
  have hcj_eq : ∀ j ∈ Finset.Icc 1 p,
      covCoeffSep (shiftLeg p) (shiftLeg 0) (shiftLeg r) (shiftLeg s) j =
      c1 / (((j - 1).factorial : ℕ) : ℚ) *
        ∏ i ∈ Finset.Icc 1 (j - 1), (((p * (p + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjp⟩
    unfold covCoeffSep
    -- Only `y = 0, w = 0` (`z = j - x`, `z ≥ 1`) survive because `L_0 = 1` has `derivative = 0`!
    have hreduce_sum :
        (∑ x ∈ Finset.range (j + 1), ∑ y ∈ Finset.range (j + 1 - x), ∑ z ∈ Finset.range (j + 1 - x - y),
          let w := j - x - y - z
          (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
            polyInt01 (weightA ^ x * Polynomial.derivative^[x + z] (shiftLeg p) * Polynomial.derivative^[x + w] (shiftLeg r) *
              greenInt (z + w) (weightA ^ y * Polynomial.derivative^[y + w] (shiftLeg 0) * Polynomial.derivative^[y + z] (shiftLeg s)))) =
        ∑ x ∈ Finset.range j,
          let z := j - x
          (((x.factorial * z.factorial : ℕ) : ℚ)⁻¹) *
            polyInt01 (weightA ^ x * Polynomial.derivative^[j] (shiftLeg p) * Polynomial.derivative^[x] (shiftLeg r) *
              greenInt z (Polynomial.derivative^[z] (shiftLeg s))) := by
      have houter : ∀ x ∈ Finset.range (j + 1),
          (∑ y ∈ Finset.range (j + 1 - x), ∑ z ∈ Finset.range (j + 1 - x - y),
            let w := j - x - y - z
            (((x.factorial * y.factorial * z.factorial * w.factorial : ℕ) : ℚ)⁻¹) *
              polyInt01 (weightA ^ x * Polynomial.derivative^[x + z] (shiftLeg p) * Polynomial.derivative^[x + w] (shiftLeg r) *
                greenInt (z + w) (weightA ^ y * Polynomial.derivative^[y + w] (shiftLeg 0) * Polynomial.derivative^[y + z] (shiftLeg s)))) =
          if x < j then
            let z := j - x
            (((x.factorial * z.factorial : ℕ) : ℚ)⁻¹) *
              polyInt01 (weightA ^ x * Polynomial.derivative^[j] (shiftLeg p) * Polynomial.derivative^[x] (shiftLeg r) *
                greenInt z (Polynomial.derivative^[z] (shiftLeg s)))
          else 0 := by
        intro x hx
        have hx' : x ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single (j - x)]
          · simp only [Nat.sub_zero, Nat.add_zero, Nat.sub_self, zero_add, Nat.factorial_zero, mul_one,
              pow_zero, one_mul, Function.iterate_zero, id_eq, shiftLeg_zero, show x + (j - x) = j by omega]
            by_cases hxj : x < j
            · rw [ite_eq_left hxj]
            · rw [ite_eq_right hxj]
              have hxe : x = j := by omega
              subst hxe; simp only [Nat.sub_self, Function.iterate_zero, id_eq]
              have hgr0 : greenInt 0 (shiftLeg s) = Polynomial.C (polyInt01 (shiftLeg s)) := by
                unfold greenInt polyIntu1; simp only [pow_zero, one_mul]; ring
              have hLs0 : polyInt01 (shiftLeg s) = 0 := by
                have := polyInt01_shiftLeg_orth 0 s
                rw [shiftLeg_zero, one_mul, ite_eq_right (by omega)] at this; exact this
              rw [hgr0, hLs0, map_zero, mul_zero, polyInt01_zero, mul_zero]
          · intro z hz hne
            have hz' : z < j - x := by have := Finset.mem_range.mp hz; omega
            have hw : 1 ≤ j - x - 0 - z := by omega
            have hd0 : Polynomial.derivative^[0 + (j - x - 0 - z)] (shiftLeg 0) = 0 :=
              iterate_derivative_eq_zero_of_natDegree_lt _ _ (by rw [shiftLeg_natDegree]; omega)
            dsimp only; rw [hd0, mul_zero, zero_mul]; simp [greenInt, polyInt0u_zero, polyIntu1, polyInt01_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro y hy hy0
          apply Finset.sum_eq_zero; intro z _
          have hd0 : Polynomial.derivative^[y + (j - x - y - z)] (shiftLeg 0) = 0 :=
            iterate_derivative_eq_zero_of_natDegree_lt _ _ (by rw [shiftLeg_natDegree]; omega)
          dsimp only; rw [hd0, mul_zero, zero_mul]; simp [greenInt, polyInt0u_zero, polyIntu1, polyInt01_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [Finset.sum_congr rfl houter, Finset.sum_range_succ, ite_eq_right (lt_irrefl _), add_zero]
      refine Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_range.mp hx)
    rw [hreduce_sum]
    -- Apply `greenInt_shiftLeg_deriv s z` to every term `z = j - x ≥ 1` and combine via Leibniz rule!
    have hgreen : ∀ x ∈ Finset.range j,
        (((x.factorial * (j - x).factorial : ℕ) : ℚ)⁻¹) *
          polyInt01 (weightA ^ x * Polynomial.derivative^[j] (shiftLeg p) * Polynomial.derivative^[x] (shiftLeg r) *
            greenInt (j - x) (Polynomial.derivative^[j - x] (shiftLeg s))) =
        ((((j - 1).factorial * (s * (s + 1)) : ℕ) : ℚ)⁻¹) *
          polyInt01 (weightA ^ j * Polynomial.derivative^[j] (shiftLeg p) *
            (Polynomial.C (((j - 1).choose x : ℕ) : ℚ) *
              Polynomial.derivative^[x] (shiftLeg r) * Polynomial.derivative^[j - 1 - x] (Polynomial.derivative (shiftLeg s)))) := by
      intro x hx
      have hx' : x < j := Finset.mem_range.mp hx
      have hz1 : 1 ≤ j - x := by omega
      rw [greenInt_shiftLeg_deriv s (j - x) hz1 hs1]
      have hdz : Polynomial.derivative^[j - x] (shiftLeg s) =
          Polynomial.derivative^[j - 1 - x] (Polynomial.derivative (shiftLeg s)) := by
        rw [show j - x = (j - 1 - x) + 1 by omega, Function.iterate_succ_apply]
      rw [hdz]
      have hpow : weightA ^ x * Polynomial.derivative^[j] (shiftLeg p) * Polynomial.derivative^[x] (shiftLeg r) *
          (Polynomial.C (((j - x : ℕ) : ℚ) / ((s * (s + 1) : ℕ) : ℚ)) *
            (weightA ^ (j - x) * Polynomial.derivative^[j - 1 - x] (Polynomial.derivative (shiftLeg s)))) =
          Polynomial.C (((j - x : ℕ) : ℚ) / ((s * (s + 1) : ℕ) : ℚ)) *
            (weightA ^ j * Polynomial.derivative^[j] (shiftLeg p) *
              (Polynomial.derivative^[x] (shiftLeg r) * Polynomial.derivative^[j - 1 - x] (Polynomial.derivative (shiftLeg s)))) := by
        have hx_add : weightA ^ x * weightA ^ (j - x) = weightA ^ j := by rw [← pow_add, show x + (j - x) = j by omega]
        have hre : ∀ (Ax P R K Az S : Polynomial ℚ),
            Ax * P * R * (K * (Az * S)) = K * ((Ax * Az) * P * (R * S)) := fun _ _ _ _ _ _ => by ring
        rw [hre, hx_add]
      rw [hpow, polyInt01_C_mul]
      have hpull :
          weightA ^ j * Polynomial.derivative^[j] (shiftLeg p) *
            (Polynomial.C (((j - 1).choose x : ℕ) : ℚ) * Polynomial.derivative^[x] (shiftLeg r) *
              Polynomial.derivative^[j - 1 - x] (Polynomial.derivative (shiftLeg s))) =
          Polynomial.C (((j - 1).choose x : ℕ) : ℚ) *
            (weightA ^ j * Polynomial.derivative^[j] (shiftLeg p) *
              (Polynomial.derivative^[x] (shiftLeg r) * Polynomial.derivative^[j - 1 - x] (Polynomial.derivative (shiftLeg s)))) := by ring
      rw [hpull, polyInt01_C_mul]
      -- Match scalar coefficient: `(x! * (j - x)!)⁻¹ * ((j - x) / (s(s+1))) = ((j - 1)! * s(s+1))⁻¹ * C(j - 1, x)`!
      have hch := Nat.choose_mul_factorial_mul_factorial (show x ≤ j - 1 by omega)
      have hfz : (j - x).factorial = (j - x) * (j - 1 - x).factorial := by
        have := Nat.mul_factorial_pred (show j - x ≠ 0 by omega)
        rw [show j - x - 1 = j - 1 - x by omega] at this; exact this.symm
      have hsc : (((x.factorial * (j - x).factorial : ℕ) : ℚ)⁻¹) * (((j - x : ℕ) : ℚ) / ((s * (s + 1) : ℕ) : ℚ)) =
          ((((j - 1).factorial * (s * (s + 1)) : ℕ) : ℚ)⁻¹) * (((j - 1).choose x : ℕ) : ℚ) := by
        have hnat : (j - x) * (j - 1).factorial = (j - 1).choose x * (x.factorial * (j - x).factorial) := by
          calc (j - x) * (j - 1).factorial
              = (j - x) * ((j - 1).choose x * x.factorial * (j - 1 - x).factorial) := by rw [hch]
            _ = (j - 1).choose x * (x.factorial * ((j - x) * (j - 1 - x).factorial)) := by ring
            _ = (j - 1).choose x * (x.factorial * (j - x).factorial) := by rw [← hfz]
        have hq : ((j - x : ℕ) : ℚ) * ((j - 1).factorial : ℚ) =
            (((j - 1).choose x : ℕ) : ℚ) * ((x.factorial * (j - x).factorial : ℕ) : ℚ) := by exact_mod_cast hnat
        have hne1 : ((x.factorial * (j - x).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have hne2 : ((j - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : ((s * (s + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        push_cast at hne1 hne3 ⊢
        field_simp [hne1, hne2, hne3]
        push_cast at hq; linarith
      rw [← mul_assoc, hsc, mul_assoc]
    rw [Finset.sum_congr rfl hgreen, ← Finset.mul_sum, ← polyInt01_sum, ← Finset.mul_sum]
    -- Leibniz rule for `Polynomial.derivative^[k] (P * Q)`!
    have hleibniz : ∀ (k : ℕ) (P Q : Polynomial ℚ),
        Polynomial.derivative^[k] (P * Q) =
        ∑ x ∈ Finset.range (k + 1),
          Polynomial.C ((k.choose x : ℕ) : ℚ) * Polynomial.derivative^[x] P * Polynomial.derivative^[k - x] Q := by
      intro k
      induction k with
      | zero => intro P Q; simp
      | succ k ih =>
          intro P Q
          rw [Function.iterate_succ_apply', ih, map_sum]
          have hd : ∀ x ∈ Finset.range (k + 1),
              Polynomial.derivative (Polynomial.C ((k.choose x : ℕ) : ℚ) * Polynomial.derivative^[x] P * Polynomial.derivative^[k - x] Q) =
              Polynomial.C ((k.choose x : ℕ) : ℚ) * Polynomial.derivative^[x + 1] P * Polynomial.derivative^[k - x] Q +
              Polynomial.C ((k.choose x : ℕ) : ℚ) * Polynomial.derivative^[x] P * Polynomial.derivative^[k - x + 1] Q := by
            intro x _
            rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
                ← Function.iterate_succ_apply' Polynomial.derivative x P,
                ← Function.iterate_succ_apply' Polynomial.derivative (k - x) Q]
          rw [Finset.sum_congr rfl hd, Finset.sum_add_distrib]
          rw [Finset.sum_range_succ' (fun x => Polynomial.C (((k + 1).choose x : ℕ) : ℚ) *
              Polynomial.derivative^[x] P * Polynomial.derivative^[k + 1 - x] Q)]
          have hpasc :
              (∑ x ∈ Finset.range (k + 1),
                Polynomial.C (((k + 1).choose (x + 1) : ℕ) : ℚ) *
                  Polynomial.derivative^[x + 1] P * Polynomial.derivative^[k - x] Q) =
              (∑ x ∈ Finset.range (k + 1),
                Polynomial.C ((k.choose x : ℕ) : ℚ) * Polynomial.derivative^[x + 1] P * Polynomial.derivative^[k - x] Q) +
              ∑ x ∈ Finset.range (k + 1),
                Polynomial.C ((k.choose (x + 1) : ℕ) : ℚ) * Polynomial.derivative^[x + 1] P * Polynomial.derivative^[k - x] Q := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Nat.choose_succ_succ, Nat.cast_add, map_add]; ring
          have htail :
              (∑ x ∈ Finset.range (k + 1),
                Polynomial.C ((k.choose (x + 1) : ℕ) : ℚ) * Polynomial.derivative^[x + 1] P * Polynomial.derivative^[k - x] Q) +
              Polynomial.C (((k + 1).choose 0 : ℕ) : ℚ) * Polynomial.derivative^[0] P * Polynomial.derivative^[k + 1] Q =
              ∑ x ∈ Finset.range (k + 1),
                Polynomial.C ((k.choose x : ℕ) : ℚ) * Polynomial.derivative^[x] P * Polynomial.derivative^[k - x + 1] Q := by
            rw [Finset.sum_range_succ' (fun x => Polynomial.C ((k.choose x : ℕ) : ℚ) *
                  Polynomial.derivative^[x] P * Polynomial.derivative^[k - x + 1] Q),
                Finset.sum_range_succ (fun x => Polynomial.C ((k.choose (x + 1) : ℕ) : ℚ) *
                  Polynomial.derivative^[x + 1] P * Polynomial.derivative^[k - x] Q),
                Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
            simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_zero, map_zero, zero_mul, add_zero]
            congr 1
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx' := Finset.mem_range.mp hx
            rw [show k - (x + 1) + 1 = k - x by omega]
          have heq_sub : ∀ x ∈ Finset.range (k + 1), k + 1 - (x + 1) = k - x := fun _ _ => by omega
          simp only [Nat.sub_zero]
          have hcongr_rhs :
              (∑ x ∈ Finset.range (k + 1),
                Polynomial.C (((k + 1).choose (x + 1) : ℕ) : ℚ) *
                  Polynomial.derivative^[x + 1] P * Polynomial.derivative^[k + 1 - (x + 1)] Q) =
              ∑ x ∈ Finset.range (k + 1),
                Polynomial.C (((k + 1).choose (x + 1) : ℕ) : ℚ) *
                  Polynomial.derivative^[x + 1] P * Polynomial.derivative^[k - x] Q :=
            Finset.sum_congr rfl fun x hx => by rw [heq_sub x hx]
          rw [hcongr_rhs, hpasc, add_assoc, htail]
    have hrange_j : Finset.range j = Finset.range ((j - 1) + 1) := by rw [show (j - 1) + 1 = j by omega]
    rw [hrange_j, ← hleibniz (j - 1) (shiftLeg r) (Polynomial.derivative (shiftLeg s))]
    -- Integrate by parts `j - 1` times using `shiftLeg_ode_iter p`:
    -- `(weightA^k * L_p^{(k)})' = -(p(p+1) - k(k-1)) * weightA^{k-1} * L_p^{(k-1)}`!
    have hibp_step : ∀ (t : ℕ) (G : Polynomial ℚ),
        polyInt01 (weightA ^ (t + 1) * Polynomial.derivative^[t + 1] (shiftLeg p) * Polynomial.derivative G) =
        (((p * (p + 1) : ℕ) : ℚ) - ((t * (t + 1) : ℕ) : ℚ)) *
          polyInt01 (weightA ^ t * Polynomial.derivative^[t] (shiftLeg p) * G) := by
      intro t G
      have h1 := polyInt01_ibp (weightA ^ (t + 1) * Polynomial.derivative^[t + 1] (shiftLeg p)) G
      have he0 : (weightA ^ (t + 1) * Polynomial.derivative^[t + 1] (shiftLeg p)).eval 0 = 0 := by
        simp [weightA]
      have he1 : (weightA ^ (t + 1) * Polynomial.derivative^[t + 1] (shiftLeg p)).eval 1 = 0 := by
        simp [weightA]
      have hG0 : ((weightA ^ (t + 1) * Polynomial.derivative^[t + 1] (shiftLeg p)) * G).eval 0 = 0 := by
        rw [Polynomial.eval_mul, he0, zero_mul]
      have hG1 : ((weightA ^ (t + 1) * Polynomial.derivative^[t + 1] (shiftLeg p)) * G).eval 1 = 0 := by
        rw [Polynomial.eval_mul, he1, zero_mul]
      rw [hG0, hG1, sub_self, deriv_weightA_pow_shiftLeg_deriv p t] at h1
      have hlhs : polyInt01 (-(Polynomial.C (((p * (p + 1) : ℕ) : ℚ) - ((t * (t + 1) : ℕ) : ℚ)) *
            weightA ^ t * Polynomial.derivative^[t] (shiftLeg p)) * G) =
          -(((p * (p + 1) : ℕ) : ℚ) - ((t * (t + 1) : ℕ) : ℚ)) *
            polyInt01 (weightA ^ t * Polynomial.derivative^[t] (shiftLeg p) * G) := by
        have : -(Polynomial.C (((p * (p + 1) : ℕ) : ℚ) - ((t * (t + 1) : ℕ) : ℚ)) *
              weightA ^ t * Polynomial.derivative^[t] (shiftLeg p)) * G =
            Polynomial.C (-(((p * (p + 1) : ℕ) : ℚ) - ((t * (t + 1) : ℕ) : ℚ))) *
              (weightA ^ t * Polynomial.derivative^[t] (shiftLeg p) * G) := by
          rw [map_neg]; ring
        rw [this, polyInt01_C_mul]
      rw [hlhs] at h1; linarith
    have hibp_iter : ∀ (k : ℕ) (G : Polynomial ℚ),
        polyInt01 (weightA ^ (k + 1) * Polynomial.derivative^[k + 1] (shiftLeg p) * Polynomial.derivative^[k] G) =
        (∏ i ∈ Finset.Icc 1 k, (((p * (p + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ))) *
          polyInt01 (weightA * Polynomial.derivative (shiftLeg p) * G) := by
      intro k
      induction k with
      | zero => intro G; simp
      | succ k ih =>
          intro G
          rw [Function.iterate_succ_apply' Polynomial.derivative k G,
              hibp_step (k + 1) (Polynomial.derivative^[k] G), ih G,
              Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
          ring
    have hj_eq : (j - 1) + 1 = j := by omega
    have hiter := hibp_iter (j - 1) (shiftLeg r * Polynomial.derivative (shiftLeg s))
    rw [hj_eq] at hiter
    rw [hiter]
    dsimp only [c1]
    have hassoc : weightA * Polynomial.derivative (shiftLeg p) * (shiftLeg r * Polynomial.derivative (shiftLeg s)) =
        weightA * Polynomial.derivative (shiftLeg p) * shiftLeg r * Polynomial.derivative (shiftLeg s) := by ring
    rw [hassoc, Nat.cast_mul, mul_inv]
    ring
  -- Every term `j ∈ Icc 1 p` is strictly positive (`c1 > 0` and `p(p+1) > i(i+1)` for `i ≤ p - 1`)!
  refine Finset.sum_pos ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjp⟩
  rw [hcj_eq j hj]
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 (j - 1), (((p * (p + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) := by
    apply Finset.prod_pos; intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨_, hip⟩
    have hlt : i * (i + 1) < p * (p + 1) := by
      have h1 : i < p := by omega
      exact Nat.mul_lt_mul_of_lt_of_le' h1 (by omega) (by omega)
    have hq : ((i * (i + 1) : ℕ) : ℚ) < ((p * (p + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
    linarith
  have hden1 : (0 : ℚ) < ((j - 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden2 : (0 : ℚ) < ((N.descFactorial j : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  positivity

/-! ## Section 6: Lemma 9 (`lem_neighbor_pos`, `eq:L7`-`eq:L8`) -/

/-- The six explicit `greenInt` identities for `L_1` and `L_2` in Lemma 9 (`paper.tex` line 473). -/
lemma neighbor_greenInt_rows :
    let t : Polynomial ℚ := 2 * Polynomial.X - 1
    greenInt 1 (shiftLeg 1 * Polynomial.derivative (shiftLeg 2)) =
      Polynomial.C (1 / 2 : ℚ) * weightA * (1 + t ^ 2) ∧
    greenInt 2 (shiftLeg 1 * Polynomial.derivative^[2] (shiftLeg 2)) =
      Polynomial.C 2 * weightA ^ 2 * t ∧
    greenInt 1 (weightA * Polynomial.derivative (shiftLeg 1) * Polynomial.derivative^[2] (shiftLeg 2)) =
      Polynomial.C (1 / 2 : ℚ) * weightA * (5 - t ^ 2) ∧
    greenInt 1 (Polynomial.derivative (shiftLeg 1) * shiftLeg 2) =
      -(weightA ^ 2) ∧
    greenInt 2 (Polynomial.derivative (shiftLeg 1) * Polynomial.derivative (shiftLeg 2)) =
      Polynomial.C 2 * weightA ^ 2 * t ∧
    greenInt 3 (Polynomial.derivative (shiftLeg 1) * Polynomial.derivative^[2] (shiftLeg 2)) =
      Polynomial.C 6 * weightA ^ 3 := by
  intro t
  have hL1 : shiftLeg 1 = 2 * Polynomial.X - 1 := shiftLeg_one
  have hL2 : shiftLeg 2 = 6 * Polynomial.X ^ 2 - 6 * Polynomial.X + 1 := shiftLeg_two
  have hL3 : shiftLeg 3 = 20 * Polynomial.X ^ 3 - 30 * Polynomial.X ^ 2 + 12 * Polynomial.X - 1 := shiftLeg_three
  have hdL1 : Polynomial.derivative (shiftLeg 1) = Polynomial.C 2 := by
    rw [hL1]; simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
    exact (map_ofNat Polynomial.C 2).symm
  have hdL2 : Polynomial.derivative (shiftLeg 2) = 12 * Polynomial.X - 6 := by
    rw [hL2]; simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [map_ofNat]; ring
  have hd2L2 : Polynomial.derivative^[2] (shiftLeg 2) = Polynomial.C 12 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hdL2]
    simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
    exact (map_ofNat Polynomial.C 12).symm
  have hdL3 : Polynomial.derivative (shiftLeg 3) = 60 * Polynomial.X ^ 2 - 60 * Polynomial.X + 12 := by
    rw [hL3]; simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [map_ofNat]; ring
  have hd2L3 : Polynomial.derivative^[2] (shiftLeg 3) = 120 * Polynomial.X - 60 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hdL3]
    simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [map_ofNat]; ring
  have hd3L3 : Polynomial.derivative^[3] (shiftLeg 3) = Polynomial.C 120 := by
    have : Polynomial.derivative^[3] (shiftLeg 3) = Polynomial.derivative (Polynomial.derivative^[2] (shiftLeg 3)) := rfl
    rw [this, hd2L3]; simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
    exact (map_ofNat Polynomial.C 120).symm
  have hlin_add : ∀ l P Q, greenInt l (P + Q) = greenInt l P + greenInt l Q := fun l P Q => by
    unfold greenInt polyIntu1
    rw [mul_add, mul_add, polyInt0u_add, polyInt0u_add, polyInt01_add, map_add]; ring
  have hlin_smul : ∀ l (c : ℚ) P, greenInt l (Polynomial.C c * P) = Polynomial.C c * greenInt l P := fun l c P => by
    unfold greenInt polyIntu1
    have h1 : Polynomial.X ^ l * (Polynomial.C c * P) = Polynomial.C c * (Polynomial.X ^ l * P) := by ring
    have h2 : (1 - Polynomial.X) ^ l * (Polynomial.C c * P) = Polynomial.C c * ((1 - Polynomial.X) ^ l * P) := by ring
    rw [h1, h2, polyInt01_C_mul, ← Polynomial.smul_eq_C_mul, polyInt0u_smul,
        ← Polynomial.smul_eq_C_mul, polyInt0u_smul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_mul]; ring
  have hg11 := greenInt_shiftLeg_deriv 1 1 (by omega) (by omega)
  have hg31 := greenInt_shiftLeg_deriv 3 1 (by omega) (by omega)
  have hg32 := greenInt_shiftLeg_deriv 3 2 (by omega) (by omega)
  have hg33 := greenInt_shiftLeg_deriv 3 3 (by omega) (by omega)
  simp only [Function.iterate_one, pow_one] at hg11 hg31
  have hmul_cancel : ∀ (c : ℚ) (P Q : Polynomial ℚ), c ≠ 0 → Polynomial.C c * P = Polynomial.C c * Q → P = Q :=
    fun c _ _ hc h => mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hc) h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : shiftLeg 1 * Polynomial.derivative (shiftLeg 2) =
        Polynomial.C (3 / 5 : ℚ) * Polynomial.derivative (shiftLeg 1) +
        Polynomial.C (2 / 5 : ℚ) * Polynomial.derivative (shiftLeg 3) := by
      apply hmul_cancel 5 _ _ (by norm_num)
      rw [hdL1, hdL2, hdL3, hL1]
      simp only [mul_add, ← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
    rw [heq, hlin_add, hlin_smul, hlin_smul, hg11, hg31, hdL1, hdL3]
    apply hmul_cancel 60 _ _ (by norm_num)
    dsimp only [t, weightA]
    simp only [mul_add, ← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
  · have heq : shiftLeg 1 * Polynomial.derivative^[2] (shiftLeg 2) =
        Polynomial.C (1 / 5 : ℚ) * Polynomial.derivative^[2] (shiftLeg 3) := by
      apply hmul_cancel 5 _ _ (by norm_num)
      rw [hL1, hd2L2, hd2L3]
      simp only [← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
    rw [heq, hlin_smul, hg32, hd2L3]
    apply hmul_cancel 60 _ _ (by norm_num)
    dsimp only [t, weightA]
    simp only [← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
  · have heq : weightA * Polynomial.derivative (shiftLeg 1) * Polynomial.derivative^[2] (shiftLeg 2) =
        Polynomial.C (12 / 5 : ℚ) * Polynomial.derivative (shiftLeg 1) +
        Polynomial.C (-2 / 5 : ℚ) * Polynomial.derivative (shiftLeg 3) := by
      apply hmul_cancel 5 _ _ (by norm_num)
      rw [hdL1, hd2L2, hdL3]; dsimp only [weightA]
      simp only [mul_add, ← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
    rw [heq, hlin_add, hlin_smul, hlin_smul, hg11, hg31, hdL1, hdL3]
    apply hmul_cancel 60 _ _ (by norm_num)
    dsimp only [t, weightA]
    simp only [mul_add, ← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
  · have heq : Polynomial.derivative (shiftLeg 1) * shiftLeg 2 =
        Polynomial.C (1 / 5 : ℚ) * Polynomial.derivative (shiftLeg 3) +
        Polynomial.C (-1 / 5 : ℚ) * Polynomial.derivative (shiftLeg 1) := by
      apply hmul_cancel 5 _ _ (by norm_num)
      rw [hdL1, hL2, hdL3]; simp only [mul_add, ← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
    rw [heq, hlin_add, hlin_smul, hlin_smul, hg31, hg11, hdL3, hdL1]
    apply hmul_cancel 60 _ _ (by norm_num)
    dsimp only [weightA]
    simp only [mul_add, ← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
  · have heq : Polynomial.derivative (shiftLeg 1) * Polynomial.derivative (shiftLeg 2) =
        Polynomial.C (1 / 5 : ℚ) * Polynomial.derivative^[2] (shiftLeg 3) := by
      apply hmul_cancel 5 _ _ (by norm_num)
      rw [hdL1, hdL2, hd2L3]
      simp only [← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
    rw [heq, hlin_smul, hg32, hd2L3]
    apply hmul_cancel 60 _ _ (by norm_num)
    dsimp only [t, weightA]
    simp only [← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring
  · have heq : Polynomial.derivative (shiftLeg 1) * Polynomial.derivative^[2] (shiftLeg 2) =
        Polynomial.C (1 / 5 : ℚ) * Polynomial.derivative^[3] (shiftLeg 3) := by
      apply hmul_cancel 5 _ _ (by norm_num)
      rw [hdL1, hd2L2, hd3L3]
      simp only [← mul_assoc, ← map_mul]; norm_num
    rw [heq, hlin_smul, hg33, hd3L3]
    apply hmul_cancel 60 _ _ (by norm_num)
    dsimp only [weightA]
    simp only [← mul_assoc, ← map_mul]; norm_num; simp only [map_ofNat]; ring

/-- Equation `eq:L7` of Lemma 9: exact expression for `z! * c_j` (`j = z + 1 ≥ 1`). -/
lemma covCoeffSep_neighbor_eq_RS (p z : ℕ) :
    let j := z + 1
    let f := shiftLeg p
    let g := shiftLeg (p - 1)
    let t : Polynomial ℚ := 2 * Polynomial.X - 1
    let R : Polynomial ℚ := Polynomial.C (1 / 2 : ℚ) * (1 + t ^ 2) * Polynomial.derivative^[z] g +
      if z = 0 then 0 else Polynomial.C (z : ℚ) * t * Polynomial.derivative^[z - 1] g
    let S : Polynomial ℚ := -(weightA ^ 2 * Polynomial.derivative^[j] g) +
      (if z = 0 then 0 else
        Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - t ^ 2) * Polynomial.derivative^[z - 1] g +
          Polynomial.C 2 * weightA * t * Polynomial.derivative^[z] g)) +
      (if z ≤ 1 then 0 else
        Polynomial.C ((3 * z * (z - 1) : ℕ) : ℚ) * weightA * Polynomial.derivative^[z - 1] g)
    ((z.factorial : ℕ) : ℚ) * covCoeffSep f (shiftLeg 1) g (shiftLeg 2) j =
      polyInt01 (weightA ^ j * Polynomial.derivative^[j] f * R) +
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f * S) := by
  intro j f g t R S
  rcases neighbor_greenInt_rows with ⟨hr010, hr020, hr110, hr001, hr011, hr021⟩
  -- Helper: evaluate `greenInt (α + ω) (weightA^y * L_1^{(y+ω)} * L_2^{(y+α)})` for EVERY `(y, α, ω)`!
  have hL1_deg : (shiftLeg 1).natDegree = 1 := shiftLeg_natDegree 1
  have hL2_deg : (shiftLeg 2).natDegree = 2 := shiftLeg_natDegree 2
  have hgr0 : ∀ P : Polynomial ℚ, greenInt 0 P = Polynomial.C (polyInt01 P) := fun P => by
    unfold greenInt polyIntu1; simp only [pow_zero, one_mul]; ring
  have h000 : polyInt01 (shiftLeg 1 * shiftLeg 2) = 0 := by
    rw [polyInt01_shiftLeg_orth]; simp
  have h100 : polyInt01 (weightA * Polynomial.derivative (shiftLeg 1) * Polynomial.derivative (shiftLeg 2)) = 0 := by
    rw [shiftLeg_one, shiftLeg_two]
    have hd1 : Polynomial.derivative (2 * Polynomial.X - 1 : Polynomial ℚ) = Polynomial.C 2 := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
      exact (map_ofNat Polynomial.C 2).symm
    have hd2 : Polynomial.derivative (6 * Polynomial.X ^ 2 - 6 * Polynomial.X + 1 : Polynomial ℚ) =
        12 * Polynomial.X - 6 := by
      simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp only [map_ofNat]; ring
    rw [hd1, hd2]
    have hexp : weightA * Polynomial.C 2 * (12 * Polynomial.X - 6) =
        Polynomial.C (-24 : ℚ) * Polynomial.X ^ 3 + Polynomial.C 36 * Polynomial.X ^ 2 +
        Polynomial.C (-12 : ℚ) * Polynomial.X ^ 1 := by
      unfold weightA; simp only [map_neg, map_ofNat]; ring
    rw [hexp, polyInt01_add, polyInt01_add, polyInt01_C_mul, polyInt01_C_mul, polyInt01_C_mul,
        polyInt01_X_pow, polyInt01_X_pow, polyInt01_X_pow]
    norm_num
  -- Split `covCoeffSep` by `y ∈ {0, 1}` and `α ∈ {0, 1, 2}` and `ω ∈ {0, 1}`!
  -- Actually reindex `covCoeffSep` by summing over `(y, α, ω)` in `{0, 1} × {0, 1, 2} × {0, 1}` with `x = j - y - α - ω`!
  let term (x y α ω : ℕ) : ℚ :=
    (((x.factorial * y.factorial * α.factorial * ω.factorial : ℕ) : ℚ)⁻¹) *
      polyInt01 (weightA ^ x * Polynomial.derivative^[x + α] f * Polynomial.derivative^[x + ω] g *
        greenInt (α + ω) (weightA ^ y * Polynomial.derivative^[y + ω] (shiftLeg 1) * Polynomial.derivative^[y + α] (shiftLeg 2)))
  have hterm_zero : ∀ x y α ω : ℕ, (y + ω > 1 ∨ y + α > 2 ∨ (α = 0 ∧ ω = 0)) → term x y α ω = 0 := by
    intro x y α ω hbad
    dsimp only [term]
    rcases hbad with h1 | h2 | ⟨rfl, rfl⟩
    · rw [iterate_derivative_eq_zero_of_natDegree_lt _ (shiftLeg 1) (by omega)]
      simp [greenInt, polyInt0u_zero, polyIntu1, polyInt01_zero]
    · rw [iterate_derivative_eq_zero_of_natDegree_lt _ (shiftLeg 2) (by omega)]
      simp [greenInt, polyInt0u_zero, polyIntu1, polyInt01_zero]
    · rw [add_zero, hgr0]
      by_cases hy0 : y = 0
      · subst hy0; simp only [add_zero, pow_zero, one_mul, Function.iterate_zero, id_eq, h000, map_zero, mul_zero, polyInt01_zero]
      · by_cases hy1 : y = 1
        · subst hy1; simp only [add_zero, pow_one, Function.iterate_one, h100, map_zero, mul_zero, polyInt01_zero]
        · rw [iterate_derivative_eq_zero_of_natDegree_lt _ (shiftLeg 1) (by omega)]
          simp [polyInt01_zero]
  -- Extract the exact 6 surviving `(y, α, ω)` triples from `covCoeffSep`!
  have hsum6 : covCoeffSep f (shiftLeg 1) g (shiftLeg 2) j =
      term z 0 1 0 +
      (if z = 0 then 0 else term (z - 1) 0 2 0) +
      (if z = 0 then 0 else term (z - 1) 1 1 0) +
      term z 0 0 1 +
      (if z = 0 then 0 else term (z - 1) 0 1 1) +
      (if z ≤ 1 then 0 else term (z - 2) 0 2 1) := by
    unfold covCoeffSep
    -- Rewrite the triple sum over `x + y + α + ω = j` by filtering on `y ≤ 1 ∧ α ≤ 2 ∧ ω ≤ 1`!
    have hinner_x : ∀ x ∈ Finset.range (j + 1),
        (∑ y ∈ Finset.range (j + 1 - x), ∑ α ∈ Finset.range (j + 1 - x - y),
          term x y α (j - x - y - α)) =
        (if x = z then term z 0 1 0 + term z 0 0 1 else 0) +
        (if 1 ≤ z ∧ x = z - 1 then term (z - 1) 0 2 0 + term (z - 1) 1 1 0 + term (z - 1) 0 1 1 else 0) +
        (if 2 ≤ z ∧ x = z - 2 then term (z - 2) 0 2 1 else 0) := by
      intro x hx
      have hx' : x ≤ z + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      -- Split by `j - x = 0, 1, 2, 3, ≥ 4`!
      by_cases h0 : x = z + 1
      · subst h0
        have hd : j + 1 - (z + 1) = 1 := by omega
        rw [hd, Finset.sum_range_one, Nat.sub_zero, Finset.sum_range_one]
        rw [show j - (z + 1) - 0 - 0 = 0 by omega, hterm_zero _ 0 0 0 (Or.inr (Or.inr ⟨rfl, rfl⟩))]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · by_cases h1 : x = z
        · subst x
          have hd : j + 1 - z = 2 := by omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
            Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have e1 : j - z - 0 - 0 = 1 := by omega
          have e2 : j - z - 0 - 1 = 0 := by omega
          have e3 : j - z - 1 - 0 = 0 := by omega
          rw [e1, e2, e3, hterm_zero z 1 0 0 (Or.inr (Or.inr ⟨rfl, rfl⟩))]
          rw [ite_eq_left trivial, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
        · by_cases h2 : 1 ≤ z ∧ x = z - 1
          · rcases h2 with ⟨hz1, rfl⟩
            have hd : j + 1 - (z - 1) = 3 := by omega
            rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
            simp only [show (3 : ℕ) - 0 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
              show (3 : ℕ) - 2 = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
            have e00 : j - (z - 1) - 0 - 0 = 2 := by omega
            have e01 : j - (z - 1) - 0 - 1 = 1 := by omega
            have e02 : j - (z - 1) - 0 - 2 = 0 := by omega
            have e10 : j - (z - 1) - 1 - 0 = 1 := by omega
            have e11 : j - (z - 1) - 1 - 1 = 0 := by omega
            have e20 : j - (z - 1) - 2 - 0 = 0 := by omega
            rw [e00, e01, e02, e10, e11, e20,
                hterm_zero _ 0 0 2 (Or.inl (by omega)),
                hterm_zero _ 1 0 1 (Or.inl (by omega)),
                hterm_zero _ 2 0 0 (Or.inl (by omega))]
            rw [ite_eq_right (by omega), ite_eq_left ⟨hz1, trivial⟩, ite_eq_right (by omega)]; ring
          · by_cases h3 : 2 ≤ z ∧ x = z - 2
            · rcases h3 with ⟨hz2, rfl⟩
              have hd : j + 1 - (z - 2) = 4 := by omega
              rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
              simp only [show (4 : ℕ) - 0 = 4 by rfl, show (4 : ℕ) - 1 = 3 by rfl,
                show (4 : ℕ) - 2 = 2 by rfl, show (4 : ℕ) - 3 = 1 by rfl,
                Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
              have e00 : j - (z - 2) - 0 - 0 = 3 := by omega
              have e01 : j - (z - 2) - 0 - 1 = 2 := by omega
              have e02 : j - (z - 2) - 0 - 2 = 1 := by omega
              have e03 : j - (z - 2) - 0 - 3 = 0 := by omega
              have e10 : j - (z - 2) - 1 - 0 = 2 := by omega
              have e11 : j - (z - 2) - 1 - 1 = 1 := by omega
              have e12 : j - (z - 2) - 1 - 2 = 0 := by omega
              have e20 : j - (z - 2) - 2 - 0 = 1 := by omega
              have e21 : j - (z - 2) - 2 - 1 = 0 := by omega
              have e30 : j - (z - 2) - 3 - 0 = 0 := by omega
              rw [e00, e01, e02, e03, e10, e11, e12, e20, e21, e30,
                  hterm_zero _ 0 0 3 (Or.inl (by omega)), hterm_zero _ 0 1 2 (Or.inl (by omega)),
                  hterm_zero _ 0 3 0 (Or.inr (Or.inl (by omega))), hterm_zero _ 1 0 2 (Or.inl (by omega)),
                  hterm_zero _ 1 1 1 (Or.inl (by omega)), hterm_zero _ 1 2 0 (Or.inr (Or.inl (by omega))),
                  hterm_zero _ 2 0 1 (Or.inl (by omega)), hterm_zero _ 2 1 0 (Or.inl (by omega)),
                  hterm_zero _ 3 0 0 (Or.inl (by omega))]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hz2, trivial⟩]; ring
            · -- `j - x ≥ 4`, so `y + α + ω ≥ 4` implies `y + ω > 1 ∨ y + α > 2` ALWAYS!
              have hge4 : 4 ≤ j - x := by omega
              have hz_all : (∑ y ∈ Finset.range (j + 1 - x), ∑ α ∈ Finset.range (j + 1 - x - y),
                  term x y α (j - x - y - α)) = 0 := by
                apply Finset.sum_eq_zero; intro y hy
                apply Finset.sum_eq_zero; intro α hα
                have hy' : y < j + 1 - x := Finset.mem_range.mp hy
                have hα' : α < j + 1 - x - y := Finset.mem_range.mp hα
                exact hterm_zero x y α (j - x - y - α) (by omega)
              rw [hz_all, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; ring
    change (∑ x ∈ Finset.range (j + 1), ∑ y ∈ Finset.range (j + 1 - x), ∑ α ∈ Finset.range (j + 1 - x - y),
      term x y α (j - x - y - α)) = _
    rw [Finset.sum_congr rfl hinner_x, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ x ∈ Finset.range (j + 1), if x = z then term z 0 1 0 + term z 0 0 1 else 0) =
        term z 0 1 0 + term z 0 0 1 := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro x _ hne; rw [ite_eq_right hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hs2 : (∑ x ∈ Finset.range (j + 1),
        if 1 ≤ z ∧ x = z - 1 then term (z - 1) 0 2 0 + term (z - 1) 1 1 0 + term (z - 1) 0 1 1 else 0) =
        if z = 0 then 0 else term (z - 1) 0 2 0 + term (z - 1) 1 1 0 + term (z - 1) 0 1 1 := by
      by_cases hz0 : z = 0
      · rw [ite_eq_left hz0]; apply Finset.sum_eq_zero; intro x _; rw [ite_eq_right (by omega)]
      · rw [ite_eq_right hz0, Finset.sum_eq_single (z - 1)]
        · rw [ite_eq_left ⟨by omega, rfl⟩]
        · intro x _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hs3 : (∑ x ∈ Finset.range (j + 1),
        if 2 ≤ z ∧ x = z - 2 then term (z - 2) 0 2 1 else 0) =
        if z ≤ 1 then 0 else term (z - 2) 0 2 1 := by
      by_cases hz1 : z ≤ 1
      · rw [ite_eq_left hz1]; apply Finset.sum_eq_zero; intro x _; rw [ite_eq_right (by omega)]
      · rw [ite_eq_right hz1, Finset.sum_eq_single (z - 2)]
        · rw [ite_eq_left ⟨by omega, rfl⟩]
        · intro x _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hs1, hs2, hs3]
    by_cases hz0 : z = 0 <;> by_cases hz1 : z ≤ 1 <;> simp [hz0, hz1] <;> ring
  rw [hsum6]
  -- Evaluate each of the 6 terms multiplied by `z!` using `neighbor_greenInt_rows`!
  have hfz_ne : ((z.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ht1 : ((z.factorial : ℕ) : ℚ) * term z 0 1 0 =
      polyInt01 (weightA ^ j * Polynomial.derivative^[j] f * (Polynomial.C (1 / 2 : ℚ) * (1 + t ^ 2) * Polynomial.derivative^[z] g)) := by
    dsimp only [term]
    simp only [Nat.factorial_zero, Nat.factorial_one, mul_one, zero_add, add_zero, pow_zero, one_mul,
      Function.iterate_zero, Function.iterate_one, id_eq]
    rw [hr010, ← mul_assoc, mul_inv_cancel₀ hfz_ne, one_mul]
    congr 1; dsimp only [j]; rw [pow_succ]; ring
  have ht4 : ((z.factorial : ℕ) : ℚ) * term z 0 0 1 =
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f * (-(weightA ^ 2 * Polynomial.derivative^[j] g))) := by
    dsimp only [term]
    simp only [Nat.factorial_zero, Nat.factorial_one, mul_one, zero_add, add_zero, pow_zero, one_mul,
      Function.iterate_zero, Function.iterate_one, id_eq]
    rw [hr001, ← mul_assoc, mul_inv_cancel₀ hfz_ne, one_mul]
    congr 1; dsimp only [j]; ring
  have ht2 : ((z.factorial : ℕ) : ℚ) * (if z = 0 then 0 else term (z - 1) 0 2 0) =
      polyInt01 (weightA ^ j * Polynomial.derivative^[j] f *
        (if z = 0 then 0 else Polynomial.C (z : ℚ) * t * Polynomial.derivative^[z - 1] g)) := by
    by_cases hz0 : z = 0
    · simp [hz0, polyInt01_zero]
    · rw [ite_eq_right hz0, ite_eq_right hz0]
      dsimp only [term]
      simp only [Nat.factorial_zero, Nat.factorial_two, mul_one, zero_add, add_zero, pow_zero, one_mul,
        Function.iterate_zero, id_eq]
      rw [hr020, show z - 1 + 2 = j by omega]
      have hfz : z.factorial = z * (z - 1).factorial := (Nat.mul_factorial_pred hz0).symm
      have hne1 : (((z - 1).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsc : ((z.factorial : ℕ) : ℚ) * (((z - 1).factorial * 2 : ℕ) : ℚ)⁻¹ = (z : ℚ) / 2 := by
        rw [hfz]; push_cast; field_simp [hne1]
      rw [← mul_assoc, hsc, ← polyInt01_C_mul]
      congr 1
      have hpow : weightA ^ (z - 1) * weightA ^ 2 = weightA ^ j := by
        rw [← pow_add, show z - 1 + 2 = j by omega]
      calc Polynomial.C ((z : ℚ) / 2) *
            (weightA ^ (z - 1) * Polynomial.derivative^[j] f * Polynomial.derivative^[z - 1] g *
              (Polynomial.C 2 * weightA ^ 2 * t))
          = (Polynomial.C ((z : ℚ) / 2) * Polynomial.C 2) *
              ((weightA ^ (z - 1) * weightA ^ 2) * Polynomial.derivative^[j] f * (t * Polynomial.derivative^[z - 1] g)) := by ring
        _ = Polynomial.C (z : ℚ) * (weightA ^ j * Polynomial.derivative^[j] f * (t * Polynomial.derivative^[z - 1] g)) := by
              rw [← map_mul, div_mul_cancel₀ _ (by norm_num), hpow]
        _ = _ := by ring
  have ht3 : ((z.factorial : ℕ) : ℚ) * (if z = 0 then 0 else term (z - 1) 1 1 0) =
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f *
        (if z = 0 then 0 else Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - t ^ 2) * Polynomial.derivative^[z - 1] g))) := by
    by_cases hz0 : z = 0
    · simp [hz0, polyInt01_zero]
    · rw [ite_eq_right hz0, ite_eq_right hz0]
      dsimp only [term]
      simp only [Nat.factorial_zero, Nat.factorial_one, mul_one, add_zero, pow_one, Function.iterate_one]
      rw [hr110, show z - 1 + 1 = z by omega]
      have hfz : z.factorial = z * (z - 1).factorial := (Nat.mul_factorial_pred hz0).symm
      have hne1 : (((z - 1).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsc : ((z.factorial : ℕ) : ℚ) * (((z - 1).factorial : ℕ) : ℚ)⁻¹ = (z : ℚ) := by
        rw [hfz]; push_cast; field_simp [hne1]
      rw [← mul_assoc, hsc, ← polyInt01_C_mul]
      congr 1
      have hpow : weightA ^ (z - 1) * weightA = weightA ^ z := by
        rw [← pow_succ, show z - 1 + 1 = z by omega]
      calc Polynomial.C (z : ℚ) *
            (weightA ^ (z - 1) * Polynomial.derivative^[z] f * Polynomial.derivative^[z - 1] g *
              (Polynomial.C (1 / 2 : ℚ) * weightA * (5 - t ^ 2)))
          = (weightA ^ (z - 1) * weightA) * Polynomial.derivative^[z] f *
              (Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - t ^ 2) * Polynomial.derivative^[z - 1] g)) := by ring
        _ = _ := by rw [hpow]
  have ht5 : ((z.factorial : ℕ) : ℚ) * (if z = 0 then 0 else term (z - 1) 0 1 1) =
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f *
        (if z = 0 then 0 else Polynomial.C (z : ℚ) * (Polynomial.C 2 * weightA * t * Polynomial.derivative^[z] g))) := by
    by_cases hz0 : z = 0
    · simp [hz0, polyInt01_zero]
    · rw [ite_eq_right hz0, ite_eq_right hz0]
      dsimp only [term]
      simp only [Nat.factorial_zero, Nat.factorial_one, mul_one, zero_add, pow_zero, one_mul, Function.iterate_one]
      rw [hr011, show z - 1 + 1 = z by omega]
      have hfz : z.factorial = z * (z - 1).factorial := (Nat.mul_factorial_pred hz0).symm
      have hne1 : (((z - 1).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsc : ((z.factorial : ℕ) : ℚ) * (((z - 1).factorial : ℕ) : ℚ)⁻¹ = (z : ℚ) := by
        rw [hfz]; push_cast; field_simp [hne1]
      rw [← mul_assoc, hsc, ← polyInt01_C_mul]
      congr 1
      have hpow : weightA ^ (z - 1) * weightA ^ 2 = weightA ^ z * weightA := by
        rw [sq, ← mul_assoc, ← pow_succ, show z - 1 + 1 = z by omega]
      calc Polynomial.C (z : ℚ) *
            (weightA ^ (z - 1) * Polynomial.derivative^[z] f * Polynomial.derivative^[z] g *
              (Polynomial.C 2 * weightA ^ 2 * t))
          = (weightA ^ (z - 1) * weightA ^ 2) * Polynomial.derivative^[z] f *
              (Polynomial.C (z : ℚ) * (Polynomial.C 2 * t * Polynomial.derivative^[z] g)) := by ring
        _ = _ := by rw [hpow]; ring
  have ht6 : ((z.factorial : ℕ) : ℚ) * (if z ≤ 1 then 0 else term (z - 2) 0 2 1) =
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f *
        (if z ≤ 1 then 0 else Polynomial.C ((3 * z * (z - 1) : ℕ) : ℚ) * weightA * Polynomial.derivative^[z - 1] g)) := by
    by_cases hz1 : z ≤ 1
    · simp [hz1, polyInt01_zero]
    · rw [ite_eq_right hz1, ite_eq_right hz1]
      dsimp only [term]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, mul_one, zero_add, pow_zero, one_mul,
        Function.iterate_one]
      rw [hr021, show z - 2 + 2 = z by omega, show z - 2 + 1 = z - 1 by omega]
      have hfz1 : z.factorial = z * (z - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      have hfz2 : (z - 1).factorial = (z - 1) * (z - 2).factorial := by
        have := (Nat.mul_factorial_pred (n := z - 1) (by omega)).symm
        rwa [show z - 1 - 1 = z - 2 by omega] at this
      have hne2 : (((z - 2).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsc : ((z.factorial : ℕ) : ℚ) * (((z - 2).factorial * 2 : ℕ) : ℚ)⁻¹ =
          ((z * (z - 1) : ℕ) : ℚ) / 2 := by
        rw [hfz1, hfz2]; push_cast; field_simp [hne2]
      rw [← mul_assoc, hsc, ← polyInt01_C_mul]
      congr 1
      have hpow : weightA ^ (z - 2) * weightA ^ 3 = weightA ^ z * weightA := by
        rw [pow_succ, ← mul_assoc, ← pow_add, show z - 2 + 2 = z by omega]
      have h3 : Polynomial.C (((z * (z - 1) : ℕ) : ℚ) / 2) * Polynomial.C 6 =
          Polynomial.C ((3 * z * (z - 1) : ℕ) : ℚ) := by
        rw [← map_mul]; congr 1; push_cast; ring
      calc Polynomial.C (((z * (z - 1) : ℕ) : ℚ) / 2) *
            (weightA ^ (z - 2) * Polynomial.derivative^[z] f * Polynomial.derivative^[z - 1] g *
              (Polynomial.C 6 * weightA ^ 3))
          = (Polynomial.C (((z * (z - 1) : ℕ) : ℚ) / 2) * Polynomial.C 6) *
              ((weightA ^ (z - 2) * weightA ^ 3) * Polynomial.derivative^[z] f * Polynomial.derivative^[z - 1] g) := by ring
        _ = _ := by rw [h3, hpow]; ring
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, ht1, ht2, ht3, ht4, ht5, ht6]
  -- Combine the `R` terms (`ht1 + ht2`) and `S` terms (`ht4 + ht3 + ht5 + ht6`)!
  have hR_sum :
      polyInt01 (weightA ^ j * Polynomial.derivative^[j] f * (Polynomial.C (1 / 2 : ℚ) * (1 + t ^ 2) * Polynomial.derivative^[z] g)) +
      polyInt01 (weightA ^ j * Polynomial.derivative^[j] f *
        (if z = 0 then 0 else Polynomial.C (z : ℚ) * t * Polynomial.derivative^[z - 1] g)) =
      polyInt01 (weightA ^ j * Polynomial.derivative^[j] f * R) := by
    rw [← polyInt01_add, ← mul_add]
  have hS_sum :
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f * (-(weightA ^ 2 * Polynomial.derivative^[j] g))) +
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f *
        (if z = 0 then 0 else Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - t ^ 2) * Polynomial.derivative^[z - 1] g))) +
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f *
        (if z = 0 then 0 else Polynomial.C (z : ℚ) * (Polynomial.C 2 * weightA * t * Polynomial.derivative^[z] g))) +
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f *
        (if z ≤ 1 then 0 else Polynomial.C ((3 * z * (z - 1) : ℕ) : ℚ) * weightA * Polynomial.derivative^[z - 1] g)) =
      polyInt01 (weightA ^ z * Polynomial.derivative^[z] f * S) := by
    rw [← polyInt01_add, ← polyInt01_add, ← polyInt01_add]
    congr 1; dsimp only [S]
    by_cases hz0 : z = 0 <;> by_cases hz1 : z ≤ 1 <;> simp [hz0, hz1] <;> ring
  linarith

/-- Change of variable to `t = 2u - 1` (`u = (t + 1) / 2`): `tPoly P (t) = P((t + 1) / 2)`. -/
noncomputable def tPoly (P : Polynomial ℚ) : Polynomial ℚ :=
  P.comp (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1))

lemma tPoly_add (P Q : Polynomial ℚ) : tPoly (P + Q) = tPoly P + tPoly Q := by
  unfold tPoly; rw [Polynomial.add_comp]

lemma tPoly_sub (P Q : Polynomial ℚ) : tPoly (P - Q) = tPoly P - tPoly Q := by
  unfold tPoly; rw [Polynomial.sub_comp]

lemma tPoly_mul (P Q : Polynomial ℚ) : tPoly (P * Q) = tPoly P * tPoly Q := by
  unfold tPoly; rw [Polynomial.mul_comp]

lemma tPoly_C (c : ℚ) : tPoly (Polynomial.C c) = Polynomial.C c := by
  unfold tPoly; rw [Polynomial.C_comp]

lemma tPoly_t : tPoly (2 * Polynomial.X - 1) = Polynomial.X := by
  unfold tPoly
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.one_comp, Polynomial.ofNat_comp]
  have h2 : ((2 : ℕ) : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
    rw [← Polynomial.C_eq_natCast, ← map_mul]; norm_num
  rw [← mul_assoc, h2, one_mul]; ring

lemma tPoly_weightA : tPoly weightA = Polynomial.C (1 / 4 : ℚ) * (1 - Polynomial.X ^ 2) := by
  unfold tPoly weightA
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
  have h1 : (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)) * (1 - Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)) =
      (Polynomial.C (1 / 2 : ℚ) * Polynomial.C (1 / 2 : ℚ)) * (1 - Polynomial.X ^ 2) +
      (Polynomial.C (1 / 2 : ℚ) - 2 * (Polynomial.C (1 / 2 : ℚ) * Polynomial.C (1 / 2 : ℚ))) * (Polynomial.X + 1) := by
    ring
  rw [h1, ← map_mul, show (2 : Polynomial ℚ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm, ← map_mul]
  norm_num

lemma tPoly_comp_two_X_sub_one (P : Polynomial ℚ) :
    (tPoly P).comp (2 * Polynomial.X - 1) = P := by
  unfold tPoly
  rw [Polynomial.comp_assoc]
  have hlin : (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)).comp (2 * Polynomial.X - 1) = Polynomial.X := by
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    have h2 : Polynomial.C (1 / 2 : ℚ) * (2 : Polynomial ℚ) = 1 := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm, ← map_mul]; norm_num
    have hre : Polynomial.C (1 / 2 : ℚ) * (2 * Polynomial.X - 1 + 1) =
        (Polynomial.C (1 / 2 : ℚ) * 2) * Polynomial.X := by ring
    rw [hre, h2, one_mul]
  rw [hlin, Polynomial.comp_X]

lemma tPoly_injective {P Q : Polynomial ℚ} (h : tPoly P = tPoly Q) : P = Q := by
  have := congrArg (fun R : Polynomial ℚ => R.comp (2 * Polynomial.X - 1)) h
  rwa [tPoly_comp_two_X_sub_one, tPoly_comp_two_X_sub_one] at this

lemma tPoly_deriv (P : Polynomial ℚ) :
    tPoly (Polynomial.derivative P) = Polynomial.C 2 * Polynomial.derivative (tPoly P) := by
  unfold tPoly
  rw [Polynomial.derivative_comp]
  have hd : Polynomial.derivative (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)) = Polynomial.C (1 / 2 : ℚ) := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_add]
  rw [hd, ← mul_assoc, ← map_mul]
  norm_num

lemma tPoly_deriv_iter (k : ℕ) (P : Polynomial ℚ) :
    tPoly (Polynomial.derivative^[k] P) = Polynomial.C ((2 : ℚ) ^ k) * Polynomial.derivative^[k] (tPoly P) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', tPoly_deriv, ih, Polynomial.derivative_C_mul,
          Function.iterate_succ_apply', pow_succ, map_mul]; ring

lemma tPoly_natDegree (P : Polynomial ℚ) : (tPoly P).natDegree = P.natDegree := by
  unfold tPoly
  rw [Polynomial.natDegree_comp]
  have hd : (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num), ← map_one Polynomial.C, Polynomial.natDegree_X_add_C]
  rw [hd, mul_one]

lemma tPoly_leadingCoeff (P : Polynomial ℚ) :
    (tPoly P).leadingCoeff = (1 / 2 : ℚ) ^ P.natDegree * P.leadingCoeff := by
  unfold tPoly
  have hd : (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num), ← map_one Polynomial.C, Polynomial.natDegree_X_add_C]
  rw [Polynomial.leadingCoeff_comp (by omega)]
  have hlc : (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)).leadingCoeff = (1 / 2 : ℚ) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← map_one Polynomial.C,
        Polynomial.leadingCoeff_X_add_C, mul_one]
  rw [hlc, mul_comm]

/-- `tPoly` of `L_n^{(i)}` (`i ≤ n`): exact degree `n - i`, positive leading coefficient,
parity `n - i`, and subleading `[t^{k - 2}]`-coefficient `-k(k-1)/(2(2n-1)) * lc`! -/
lemma tPoly_shiftLeg_deriv_props (n i : ℕ) (hin : i ≤ n) :
    let Q := tPoly (Polynomial.derivative^[i] (shiftLeg n))
    let k := n - i
    Q.natDegree = k ∧
    0 < Q.leadingCoeff ∧
    Q.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ k) * Q ∧
    (2 ≤ k → Q.coeff (k - 2) = -(((k * (k - 1) : ℕ) : ℚ) / (2 * ((2 * n - 1 : ℕ) : ℚ))) * Q.leadingCoeff) := by
  intro Q k
  have hstep : ∀ m : ℕ, m ≤ n →
      (Polynomial.derivative^[m] (shiftLeg n)).natDegree = n - m ∧
      0 < (Polynomial.derivative^[m] (shiftLeg n)).leadingCoeff := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨by rw [Function.iterate_zero, id_eq, shiftLeg_natDegree, Nat.sub_zero], ?_⟩
        rw [Function.iterate_zero, id_eq, shiftLeg_leadingCoeff]
        exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    | succ m ih =>
        intro hm
        rcases ih (by omega) with ⟨hd, hlc⟩
        rw [Function.iterate_succ_apply']
        have hd' : (Polynomial.derivative (Polynomial.derivative^[m] (shiftLeg n))).natDegree = n - (m + 1) := by
          rw [Polynomial.natDegree_derivative, hd]; omega
        have hlc' : (Polynomial.derivative (Polynomial.derivative^[m] (shiftLeg n))).leadingCoeff =
            ((n - m : ℕ) : ℚ) * (Polynomial.derivative^[m] (shiftLeg n)).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hd', Polynomial.coeff_derivative,
              show n - (m + 1) + 1 = n - m by omega]
          have hcast : ((n - (m + 1) : ℕ) : ℚ) + 1 = ((n - m : ℕ) : ℚ) := by
            exact_mod_cast (show n - (m + 1) + 1 = n - m by omega)
          rw [hcast, ← hd, ← Polynomial.leadingCoeff, mul_comm]
        refine ⟨hd', ?_⟩
        rw [hlc']; have h1 : (0 : ℚ) < ((n - m : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega); positivity
  have hdeg_u : (Polynomial.derivative^[i] (shiftLeg n)).natDegree = k := (hstep i hin).1
  have hlc_u_pos : 0 < (Polynomial.derivative^[i] (shiftLeg n)).leadingCoeff := (hstep i hin).2
  have hQ_deg : Q.natDegree = k := by dsimp only [Q]; rw [tPoly_natDegree, hdeg_u]
  have hQ_lc : 0 < Q.leadingCoeff := by
    dsimp only [Q]; rw [tPoly_leadingCoeff]; positivity
  -- Parity of `Q`: from `shiftLeg_symm n`: `(shiftLeg n).comp (1 - X) = (-1)^n * shiftLeg n`,
  -- differentiate `i` times and apply `tPoly`!
  have hQ_par : Q.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ k) * Q := by
    have hsym_u : ∀ m : ℕ, (Polynomial.derivative^[m] (shiftLeg n)).comp (1 - Polynomial.X) =
        Polynomial.C ((-1 : ℚ) ^ (n + m)) * Polynomial.derivative^[m] (shiftLeg n) := by
      intro m
      induction m with
      | zero => simpa using shiftLeg_symm n
      | succ m ih =>
          have hd := congrArg Polynomial.derivative ih
          rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
              Polynomial.derivative_X, zero_sub, neg_one_mul, Polynomial.derivative_C_mul] at hd
          rw [Function.iterate_succ_apply']
          have hneg : (Polynomial.derivative (Polynomial.derivative^[m] (shiftLeg n))).comp (1 - Polynomial.X) =
              -(Polynomial.C ((-1 : ℚ) ^ (n + m)) * Polynomial.derivative (Polynomial.derivative^[m] (shiftLeg n))) := by
            linear_combination -hd
          rw [hneg, show n + (m + 1) = (n + m) + 1 by omega, pow_succ, map_mul]; simp
    have hcomp : ((Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)).comp (-Polynomial.X)) =
        (1 - Polynomial.X : Polynomial ℚ).comp (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)) := by
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.C_comp,
        Polynomial.X_comp, Polynomial.one_comp]
      have h2 : Polynomial.C (1 / 2 : ℚ) * 2 = (1 : Polynomial ℚ) := by
        rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm, ← map_mul]; norm_num
      linear_combination h2
    dsimp only [Q, tPoly]
    rw [Polynomial.comp_assoc, hcomp, ← Polynomial.comp_assoc, hsym_u i, Polynomial.mul_comp, Polynomial.C_comp]
    congr 1; congr 1
    have hpar_eq : ((-1 : ℚ) ^ (n + i)) = (-1 : ℚ) ^ (n - i) := by
      have h2 : n + i = (n - i) + 2 * i := by omega
      rw [h2, pow_add, pow_mul]; norm_num
    rw [hpar_eq]
  refine ⟨hQ_deg, hQ_lc, hQ_par, ?_⟩
  -- Subleading `[t^{k - 2}]` coefficient from `shiftLeg_ode_iter n i` transferred via `tPoly`!
  intro hk2
  have hode_clean :
      weightA * Polynomial.derivative^[i + 2] (shiftLeg n) +
      Polynomial.C ((i + 1 : ℕ) : ℚ) * (1 - 2 * Polynomial.X) * Polynomial.derivative^[i + 1] (shiftLeg n) +
      Polynomial.C (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) * Polynomial.derivative^[i] (shiftLeg n) = 0 := by
    have hode := shiftLeg_ode_iter n i
    have hcast : ((((n * (n + 1) : ℤ) - (i * (i + 1) : ℤ) : ℤ) : ℚ)) =
        ((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ) := by push_cast; ring
    rw [hcast, ← mul_assoc] at hode
    exact hode
  -- Transfer `hode_clean` via `tPoly`!
  -- Using `tPoly weightA = (1/4)(1 - t^2)`, `tPoly (1 - 2u) = -t`,
  -- `tPoly (L^{(i+1)}) = 2 Q'`, `tPoly (L^{(i+2)}) = 4 Q''`:
  have hode_t :
      (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.derivative Q) -
      Polynomial.C ((2 * (i + 1) : ℕ) : ℚ) * Polynomial.X * Polynomial.derivative Q +
      Polynomial.C (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) * Q = 0 := by
    have ht0 := congrArg tPoly hode_clean
    rw [tPoly_add, tPoly_add, tPoly_mul, tPoly_mul, tPoly_mul, tPoly_mul, tPoly_C, tPoly_C, tPoly_weightA] at ht0
    have h12 : tPoly (1 - 2 * Polynomial.X) = -Polynomial.X := by
      have : (1 - 2 * Polynomial.X : Polynomial ℚ) = -(2 * Polynomial.X - 1) := by ring
      rw [this]; unfold tPoly; rw [Polynomial.neg_comp]; exact congrArg Neg.neg tPoly_t
    have hd1 : tPoly (Polynomial.derivative^[i + 1] (shiftLeg n)) = Polynomial.C 2 * Polynomial.derivative Q := by
      rw [Function.iterate_succ_apply', tPoly_deriv]
    have hd2 : tPoly (Polynomial.derivative^[i + 2] (shiftLeg n)) =
        Polynomial.C 4 * Polynomial.derivative (Polynomial.derivative Q) := by
      rw [Function.iterate_succ_apply', tPoly_deriv, hd1, Polynomial.derivative_C_mul]
      rw [← mul_assoc, ← map_mul]; norm_num
    have h0 : tPoly 0 = 0 := by unfold tPoly; simp
    rw [h12, hd1, hd2, h0] at ht0
    have hc4 : Polynomial.C (1 / 4 : ℚ) * (1 - Polynomial.X ^ 2) * (Polynomial.C 4 * Polynomial.derivative (Polynomial.derivative Q)) =
        (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.derivative Q) := by
      calc Polynomial.C (1 / 4 : ℚ) * (1 - Polynomial.X ^ 2) * (Polynomial.C 4 * Polynomial.derivative (Polynomial.derivative Q))
          = (Polynomial.C (1 / 4 : ℚ) * Polynomial.C 4) * ((1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.derivative Q)) := by ring
        _ = _ := by rw [← map_mul]; norm_num
    have hc2 : Polynomial.C ((i + 1 : ℕ) : ℚ) * -Polynomial.X * (Polynomial.C 2 * Polynomial.derivative Q) =
        -(Polynomial.C ((2 * (i + 1) : ℕ) : ℚ) * Polynomial.X * Polynomial.derivative Q) := by
      push_cast; rw [map_mul, map_ofNat]; ring
    rw [hc4, hc2] at ht0
    linear_combination ht0
  -- Take the `[t^{k - 2}]`-coefficient of `hode_t`!
  have hcoeff := congrArg (fun P : Polynomial ℚ => P.coeff (k - 2)) hode_t
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero, Polynomial.coeff_C_mul] at hcoeff
  have hc_sub : ((1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.derivative Q)).coeff (k - 2) =
      ((k * (k - 1) : ℕ) : ℚ) * Q.coeff k - (((k - 2) * (k - 3) : ℕ) : ℚ) * Q.coeff (k - 2) := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub]
    have h1 : (Polynomial.derivative (Polynomial.derivative Q)).coeff (k - 2) =
        ((k * (k - 1) : ℕ) : ℚ) * Q.coeff k := by
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, show k - 2 + 1 + 1 = k by omega,
          show k - 2 + 1 = k - 1 by omega]
      have hc1 : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast (show k - 1 + 1 = k by omega)
      have hc2 : ((k - 2 : ℕ) : ℚ) + 1 = ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show k - 2 + 1 = k - 1 by omega)
      rw [hc1, hc2, Nat.cast_mul]; ring
    have h2 : (Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative Q)).coeff (k - 2) =
        (((k - 2) * (k - 3) : ℕ) : ℚ) * Q.coeff (k - 2) := by
      by_cases hk4 : 4 ≤ k
      · rw [Polynomial.coeff_X_pow_mul']
        rw [ite_eq_left (by omega), Polynomial.coeff_derivative, Polynomial.coeff_derivative,
            show k - 2 - 2 + 1 + 1 = k - 2 by omega, show k - 2 - 2 + 1 = k - 3 by omega]
        have hc1 : ((k - 3 : ℕ) : ℚ) + 1 = ((k - 2 : ℕ) : ℚ) := by exact_mod_cast (show k - 3 + 1 = k - 2 by omega)
        have hc2 : ((k - 2 - 2 : ℕ) : ℚ) + 1 = ((k - 3 : ℕ) : ℚ) := by exact_mod_cast (show k - 2 - 2 + 1 = k - 3 by omega)
        rw [hc1, hc2, Nat.cast_mul]; ring
      · by_cases hk3 : k = 3
        · rw [hk3, show (3 : ℕ) - 2 = 1 by rfl, Polynomial.coeff_X_pow_mul']; simp
        · have hk2' : k = 2 := by omega
          rw [hk2']; simp
    rw [h1, h2]
  have hc_mid : (Polynomial.X * Polynomial.derivative Q).coeff (k - 2) =
      ((k - 2 : ℕ) : ℚ) * Q.coeff (k - 2) := by
    by_cases hk3 : 3 ≤ k
    · rw [show k - 2 = (k - 3) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
          show k - 3 + 1 = k - 2 by omega]
      have hc1 : ((k - 3 : ℕ) : ℚ) + 1 = ((k - 2 : ℕ) : ℚ) := by exact_mod_cast (show k - 3 + 1 = k - 2 by omega)
      rw [hc1]; ring
    · have hk2' : k = 2 := by omega
      rw [hk2']; simp
  have hmid_mul : (Polynomial.C ((2 * (i + 1) : ℕ) : ℚ) * Polynomial.X * Polynomial.derivative Q).coeff (k - 2) =
      ((2 * (i + 1) : ℕ) : ℚ) * (((k - 2 : ℕ) : ℚ) * Q.coeff (k - 2)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, hc_mid]
  rw [hc_sub, hmid_mul] at hcoeff
  have hQ_lc_eq : Q.coeff k = Q.leadingCoeff := by rw [Polynomial.leadingCoeff, hQ_deg]
  rw [hQ_lc_eq] at hcoeff
  -- Check the factor multiplying `Q.coeff (k - 2)` equals `2 * (2n - 1)`!
  have hfactor_eq :
      (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) -
      ((2 * (i + 1) : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ) -
      (((k - 2) * (k - 3) : ℕ) : ℚ) =
      2 * ((2 * n - 1 : ℕ) : ℚ) := by
    have hn_eq : (n : ℚ) = (i : ℚ) + (k : ℚ) := by exact_mod_cast (show n = i + k by omega)
    have h2n1 : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
      have h : (2 * n - 1) + 1 = 2 * n := by omega
      have hr : ((2 * n - 1 : ℕ) : ℚ) + 1 = 2 * (n : ℚ) := by exact_mod_cast h
      linarith
    have hk2' : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
      have h : (k - 2) + 2 = k := by omega
      have hr : ((k - 2 : ℕ) : ℚ) + 2 = (k : ℚ) := by exact_mod_cast h
      linarith
    have hk23 : (((k - 2) * (k - 3) : ℕ) : ℚ) = ((k : ℚ) - 2) * ((k : ℚ) - 3) := by
      by_cases hk3 : 3 ≤ k
      · have h : (k - 3) + 3 = k := by omega
        have hr : ((k - 3 : ℕ) : ℚ) + 3 = (k : ℚ) := by exact_mod_cast h
        have hr' : ((k - 3 : ℕ) : ℚ) = (k : ℚ) - 3 := by linarith
        rw [Nat.cast_mul, hk2', hr']
      · have hk2e : k = 2 := by omega
        rw [hk2e]; norm_num
    rw [hk23, h2n1, hk2']
    push_cast
    rw [hn_eq]; ring
  have hlin : (2 * ((2 * n - 1 : ℕ) : ℚ)) * Q.coeff (k - 2) =
      -((k * (k - 1) : ℕ) : ℚ) * Q.leadingCoeff := by
    rw [← hfactor_eq]; linarith
  have h2n1_ne : ((2 * n - 1 : ℕ) : ℚ) ≠ 0 := by
    have : 0 < 2 * n - 1 := by omega
    positivity
  field_simp [h2n1_ne]
  linarith

/-- Weighted orthogonality of `L_{i+k}^{(i)}` with respect to `weightA^i`:
orthogonal to every polynomial of degree `< k`, and to `L_{i+k'}^{(i)}` for `k' ≠ k`! -/
lemma polyInt01_weightA_shiftLeg_deriv_orth_lt (i k : ℕ) (P : Polynomial ℚ) (hP : P.natDegree < k) :
    polyInt01 (weightA ^ i * Polynomial.derivative^[i] (shiftLeg (i + k)) * P) = 0 := by
  -- Integrate by parts `i` times backwards? Better: use `shiftLeg_rodrigues (i + k)` directly with `polyInt01_iter_ibp`!
  -- `((i+k)! * L_{i+k})^{(i)} = (X^{i+k} (X - 1)^{i+k})^{(2i + k)}`!
  -- Wait: even simpler! `polyInt01_iter_ibp` on `weightA^i * P` against `L_{i+k}^{(i)}` moves `i` derivatives onto `weightA^i * P`
  -- giving `deg ( (weightA^i * P)^{(i)} ) ≤ 2i + (k - 1) - i = i + k - 1 < i + k`, so `polyInt01_shiftLeg_mul_of_natDegree_lt` kills it!
  have hibp : polyInt01 (Polynomial.derivative^[i] (weightA ^ i * P) * shiftLeg (i + k)) =
      (-1 : ℚ) ^ i * polyInt01 ((weightA ^ i * P) * Polynomial.derivative^[i] (shiftLeg (i + k))) := by
    have hzero : ∀ j < i, (Polynomial.derivative^[j] (weightA ^ i * P)).eval 0 = 0 ∧
        (Polynomial.derivative^[j] (weightA ^ i * P)).eval 1 = 0 := by
      intro j hj
      have hd0 : (Polynomial.X : Polynomial ℚ) ^ (i - j) ∣ Polynomial.derivative^[j] (weightA ^ i * P) := by
        have hinit : (Polynomial.X : Polynomial ℚ) ^ i ∣ weightA ^ i * P := by
          unfold weightA; rw [mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hstep : ∀ (m r : ℕ) (Q : Polynomial ℚ), m ≤ r → (Polynomial.X : Polynomial ℚ) ^ r ∣ Q →
            (Polynomial.X : Polynomial ℚ) ^ (r - m) ∣ Polynomial.derivative^[m] Q := by
          intro m
          induction m with
          | zero => intro r Q _ h; simpa using h
          | succ m ih =>
              intro r Q hm h
              rcases ih r Q (by omega) h with ⟨R, hR⟩
              rw [Function.iterate_succ_apply', hR, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
              have hsub : r - m = (r - (m + 1)) + 1 := by omega
              rw [hsub, pow_succ]
              refine ⟨Polynomial.C (((r - (m + 1) + 1 : ℕ) : ℚ)) * R + Polynomial.X * Polynomial.derivative R, ?_⟩
              simp [Nat.cast_add]; ring
        exact hstep j i _ (by omega) hinit
      have hd1 : (Polynomial.X - 1 : Polynomial ℚ) ^ (i - j) ∣ Polynomial.derivative^[j] (weightA ^ i * P) := by
        have hinit : (Polynomial.X - 1 : Polynomial ℚ) ^ i ∣ weightA ^ i * P := by
          unfold weightA; rw [mul_pow]
          have hneg : (1 - Polynomial.X : Polynomial ℚ) ^ i = Polynomial.C ((-1 : ℚ) ^ i) * (Polynomial.X - 1) ^ i := by
            rw [show (1 - Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * (Polynomial.X - 1) by
                  rw [map_neg, map_one]; ring,
                mul_pow, Polynomial.C_pow]
          rw [hneg]; exact ⟨Polynomial.X ^ i * Polynomial.C ((-1 : ℚ) ^ i) * P, by ring⟩
        have hstep : ∀ (m r : ℕ) (Q : Polynomial ℚ), m ≤ r → (Polynomial.X - 1 : Polynomial ℚ) ^ r ∣ Q →
            (Polynomial.X - 1 : Polynomial ℚ) ^ (r - m) ∣ Polynomial.derivative^[m] Q := by
          intro m
          induction m with
          | zero => intro r Q _ h; simpa using h
          | succ m ih =>
              intro r Q hm h
              rcases ih r Q (by omega) h with ⟨R, hR⟩
              rw [Function.iterate_succ_apply', hR, Polynomial.derivative_mul, Polynomial.derivative_pow]
              have hdX1 : Polynomial.derivative (Polynomial.X - 1 : Polynomial ℚ) = 1 := by simp
              rw [hdX1, mul_one]
              have hsub : r - m = (r - (m + 1)) + 1 := by omega
              rw [hsub, pow_succ]
              refine ⟨Polynomial.C (((r - (m + 1) + 1 : ℕ) : ℚ)) * R + (Polynomial.X - 1) * Polynomial.derivative R, ?_⟩
              simp [Nat.cast_add]; ring
        exact hstep j i _ (by omega) hinit
      rcases hd0 with ⟨R0, hR0⟩; rcases hd1 with ⟨R1, hR1⟩
      refine ⟨?_, ?_⟩
      · rw [hR0, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), zero_mul]
      · rw [hR1, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_one, sub_self, zero_pow (by omega), zero_mul]
    exact polyInt01_iter_ibp i (weightA ^ i * P) (shiftLeg (i + k)) hzero
  have hassoc : weightA ^ i * Polynomial.derivative^[i] (shiftLeg (i + k)) * P =
      (weightA ^ i * P) * Polynomial.derivative^[i] (shiftLeg (i + k)) := by ring
  rw [hassoc]
  have hdeg : (Polynomial.derivative^[i] (weightA ^ i * P)).natDegree < i + k := by
    have hdeg_A : (weightA ^ i).natDegree ≤ 2 * i := by
      have hA : weightA.natDegree ≤ 2 := by
        unfold weightA
        have h1 : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_sub_le 1 Polynomial.X) (by simp)
        exact le_trans Polynomial.natDegree_mul_le (by simp; omega)
      have hmul := Nat.mul_le_mul_left i hA
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    have hdeg_prod : (weightA ^ i * P).natDegree ≤ 2 * i + P.natDegree :=
      le_trans (Polynomial.natDegree_mul_le) (by omega)
    have hiter_deg : ∀ m (Q : Polynomial ℚ), (Polynomial.derivative^[m] Q).natDegree ≤ Q.natDegree - m := by
      intro m
      induction m with
      | zero => intro Q; simp
      | succ m ih =>
          intro Q; rw [Function.iterate_succ_apply']
          exact le_trans (Polynomial.natDegree_derivative_le _) (by have := ih Q; omega)
    have := hiter_deg i (weightA ^ i * P)
    omega
  have hlhs0 : polyInt01 (Polynomial.derivative^[i] (weightA ^ i * P) * shiftLeg (i + k)) = 0 := by
    rw [mul_comm]; exact polyInt01_shiftLeg_mul_of_natDegree_lt (i + k) _ hdeg
  rw [hlhs0] at hibp
  have hne : (-1 : ℚ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
  exact (mul_eq_zero.mp hibp.symm).resolve_left hne

lemma polyInt01_weightA_shiftLeg_deriv_pos (n i : ℕ) (hin : i ≤ n) :
    0 < polyInt01 (weightA ^ i * Polynomial.derivative^[i] (shiftLeg n) * Polynomial.derivative^[i] (shiftLeg n)) := by
  -- Induction on `i` using the ratio identity `H_{i+1} = (n + i + 1)(n - i) H_i`!
  induction i with
  | zero =>
      simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
      rw [polyInt01_shiftLeg_mul_self]; positivity
  | succ i ih =>
      have h1 := polyInt01_ibp (weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n))
        (Polynomial.derivative^[i] (shiftLeg n))
      have he0 : (weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n)).eval 0 = 0 := by simp [weightA]
      have he1 : (weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n)).eval 1 = 0 := by simp [weightA]
      have hG0 : ((weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n)) *
          Polynomial.derivative^[i] (shiftLeg n)).eval 0 = 0 := by rw [Polynomial.eval_mul, he0, zero_mul]
      have hG1 : ((weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n)) *
          Polynomial.derivative^[i] (shiftLeg n)).eval 1 = 0 := by rw [Polynomial.eval_mul, he1, zero_mul]
      rw [hG0, hG1, sub_self, deriv_weightA_pow_shiftLeg_deriv n i,
          ← Function.iterate_succ_apply' Polynomial.derivative i (shiftLeg n)] at h1
      have hlhs : polyInt01 (-(Polynomial.C (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) *
            weightA ^ i * Polynomial.derivative^[i] (shiftLeg n)) * Polynomial.derivative^[i] (shiftLeg n)) =
          -(((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) *
            polyInt01 (weightA ^ i * Polynomial.derivative^[i] (shiftLeg n) * Polynomial.derivative^[i] (shiftLeg n)) := by
        have : -(Polynomial.C (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) *
              weightA ^ i * Polynomial.derivative^[i] (shiftLeg n)) * Polynomial.derivative^[i] (shiftLeg n) =
            Polynomial.C (-(((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ))) *
              (weightA ^ i * Polynomial.derivative^[i] (shiftLeg n) * Polynomial.derivative^[i] (shiftLeg n)) := by
          rw [map_neg]; ring
        rw [this, polyInt01_C_mul]
      rw [hlhs] at h1
      have hrat : polyInt01 (weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n) * Polynomial.derivative^[i + 1] (shiftLeg n)) =
          (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) *
            polyInt01 (weightA ^ i * Polynomial.derivative^[i] (shiftLeg n) * Polynomial.derivative^[i] (shiftLeg n)) := by
        linarith
      rw [hrat]
      have hpos1 : (0 : ℚ) < (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) := by
        have hlt : i * (i + 1) < n * (n + 1) := Nat.mul_lt_mul_of_lt_of_le' (by omega) (by omega) (by omega)
        have hq : ((i * (i + 1) : ℕ) : ℚ) < ((n * (n + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
        linarith
      exact mul_pos hpos1 (ih (by omega))

lemma polyInt01_weightA_shiftLeg_deriv_ratio (n i : ℕ) :
    polyInt01 (weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n) * Polynomial.derivative^[i + 1] (shiftLeg n)) =
    (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) *
      polyInt01 (weightA ^ i * Polynomial.derivative^[i] (shiftLeg n) * Polynomial.derivative^[i] (shiftLeg n)) := by
  have h1 := polyInt01_ibp (weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n))
    (Polynomial.derivative^[i] (shiftLeg n))
  have he0 : (weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n)).eval 0 = 0 := by simp [weightA]
  have he1 : (weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n)).eval 1 = 0 := by simp [weightA]
  have hG0 : ((weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n)) *
      Polynomial.derivative^[i] (shiftLeg n)).eval 0 = 0 := by rw [Polynomial.eval_mul, he0, zero_mul]
  have hG1 : ((weightA ^ (i + 1) * Polynomial.derivative^[i + 1] (shiftLeg n)) *
      Polynomial.derivative^[i] (shiftLeg n)).eval 1 = 0 := by rw [Polynomial.eval_mul, he1, zero_mul]
  rw [hG0, hG1, sub_self, deriv_weightA_pow_shiftLeg_deriv n i,
      ← Function.iterate_succ_apply' Polynomial.derivative i (shiftLeg n)] at h1
  have hlhs : polyInt01 (-(Polynomial.C (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) *
        weightA ^ i * Polynomial.derivative^[i] (shiftLeg n)) * Polynomial.derivative^[i] (shiftLeg n)) =
      -(((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) *
        polyInt01 (weightA ^ i * Polynomial.derivative^[i] (shiftLeg n) * Polynomial.derivative^[i] (shiftLeg n)) := by
    have : -(Polynomial.C (((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ)) *
          weightA ^ i * Polynomial.derivative^[i] (shiftLeg n)) * Polynomial.derivative^[i] (shiftLeg n) =
        Polynomial.C (-(((n * (n + 1) : ℕ) : ℚ) - ((i * (i + 1) : ℕ) : ℚ))) *
          (weightA ^ i * Polynomial.derivative^[i] (shiftLeg n) * Polynomial.derivative^[i] (shiftLeg n)) := by
      rw [map_neg]; ring
    rw [this, polyInt01_C_mul]
  rw [hlhs] at h1; linarith

/-- Projection functional `E_{i, k}(T)` in `t`-coordinates (`paper.tex` line 493). -/
noncomputable def projCoeffE (i k : ℕ) (T_t : Polynomial ℚ) : ℚ :=
  T_t.coeff k + (((k + 2) * (k + 1) : ℕ) : ℚ) / (2 * ((2 * (i + k) + 3 : ℕ) : ℚ)) * T_t.coeff (k + 2)

/-- Key projection lemma: for ANY `T` whose `t`-polynomial `T_t = tPoly T` has degree `≤ k + 2`
and parity `k`, `∫_0^1 A^i L_{i+k}^{(i)} T = (E_{i, k}(T_t) / lc_t(L_{i+k}^{(i)})) * H_i`! -/
lemma polyInt01_weightA_proj_E (i k : ℕ) (T : Polynomial ℚ)
    (hdeg : (tPoly T).natDegree ≤ k + 2)
    (hpar : (tPoly T).comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ k) * tPoly T) :
    let F_t := tPoly (Polynomial.derivative^[i] (shiftLeg (i + k)))
    polyInt01 (weightA ^ i * Polynomial.derivative^[i] (shiftLeg (i + k)) * T) =
      (projCoeffE i k (tPoly T) / F_t.leadingCoeff) *
        polyInt01 (weightA ^ i * Polynomial.derivative^[i] (shiftLeg (i + k)) * Polynomial.derivative^[i] (shiftLeg (i + k))) := by
  intro F_t
  let F := Polynomial.derivative^[i] (shiftLeg (i + k))
  let F2 := Polynomial.derivative^[i] (shiftLeg (i + (k + 2)))
  let F2_t := tPoly F2
  rcases tPoly_shiftLeg_deriv_props (i + k) i (by omega) with ⟨hF_deg, hF_lc, _, _⟩
  rcases tPoly_shiftLeg_deriv_props (i + (k + 2)) i (by omega) with ⟨hF2_deg, hF2_lc, hF2_par, hF2_sub⟩
  rw [show i + k - i = k by omega] at hF_deg
  rw [show i + (k + 2) - i = k + 2 by omega] at hF2_deg hF2_par hF2_sub
  have hF2_sub' := hF2_sub (by omega)
  rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega,
      show 2 * (i + (k + 2)) - 1 = 2 * (i + k) + 3 by omega] at hF2_sub'
  change F_t.natDegree = k at hF_deg
  change 0 < F_t.leadingCoeff at hF_lc
  change F2_t.natDegree = k + 2 at hF2_deg
  change 0 < F2_t.leadingCoeff at hF2_lc
  change F2_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (k + 2)) * F2_t at hF2_par
  change F2_t.coeff k = -((((k + 2) * (k + 1) : ℕ) : ℚ) / (2 * ((2 * (i + k) + 3 : ℕ) : ℚ))) * F2_t.leadingCoeff at hF2_sub'
  -- Decompose `T = c2 * F2 + c0 * F + Rem` with `Rem.natDegree < k`!
  let c2 : ℚ := (tPoly T).coeff (k + 2) / F2_t.leadingCoeff
  let c0 : ℚ := projCoeffE i k (tPoly T) / F_t.leadingCoeff
  let Rem : Polynomial ℚ := T - Polynomial.C c2 * F2 - Polynomial.C c0 * F
  have hRt : tPoly Rem = tPoly T - Polynomial.C c2 * F2_t - Polynomial.C c0 * F_t := by
    dsimp only [Rem, F2_t, F_t]; rw [tPoly_sub, tPoly_sub, tPoly_mul, tPoly_mul, tPoly_C, tPoly_C]
  have hzero_ge : ∀ m ≥ k, (tPoly Rem).coeff m = 0 := by
    rw [hRt]; intro m hm
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hm_gt : k + 2 < m
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (tPoly T).natDegree < m),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F2_t.natDegree < m),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F_t.natDegree < m)]; ring
    · by_cases hm2 : m = k + 2
      · subst hm2
        have hF2_c : F2_t.coeff (k + 2) = F2_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hF2_deg]
        have hF_c : F_t.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hF2_c, hF_c, mul_zero, sub_zero]
        dsimp only [c2]; field_simp [ne_of_gt hF2_lc]; ring
      · by_cases hm1 : m = k + 1
        · subst hm1
          have hpar_kill : ∀ P : Polynomial ℚ, P.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ k) * P →
              P.coeff (k + 1) = 0 := by
            intro P hP
            have hc := congrArg (fun R : Polynomial ℚ => R.coeff (k + 1)) hP
            rw [Polynomial.coeff_C_mul] at hc
            have hneg : (P.comp (-Polynomial.X)).coeff (k + 1) = (-1 : ℚ) ^ (k + 1) * P.coeff (k + 1) := by
              have heq : P.comp (-Polynomial.X) = P.comp (Polynomial.C (-1 : ℚ) * Polynomial.X) := by simp
              rw [heq]
              have hcx : ∀ (Q : Polynomial ℚ) (r : ℕ),
                  (Q.comp (Polynomial.C (-1 : ℚ) * Polynomial.X)).coeff r = (-1 : ℚ) ^ r * Q.coeff r := by
                intro Q r
                conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow Q]
                rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
                have hterm : ∀ j ∈ Finset.range (Q.natDegree + 1),
                    ((Polynomial.C (Q.coeff j) * Polynomial.X ^ j).comp (Polynomial.C (-1 : ℚ) * Polynomial.X)).coeff r =
                    if r = j then (-1 : ℚ) ^ j * Q.coeff j else 0 := by
                  intro j _
                  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
                      mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
                  split_ifs <;> ring
                rw [Finset.sum_congr rfl hterm]
                by_cases hr : r < Q.natDegree + 1
                · rw [Finset.sum_eq_single r]
                  · simp
                  · intro j _ hj; rw [ite_eq_right hj.symm]
                  · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
                · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
                  intro j hj; have := Finset.mem_range.mp hj; rw [ite_eq_right (by omega)]
              exact hcx P (k + 1)
            rw [hneg, pow_succ] at hc
            have hne : (-1 : ℚ) ^ k ≠ 0 := by positivity
            have h0 : (2 : ℚ) * (-1 : ℚ) ^ k * P.coeff (k + 1) = 0 := by linarith
            exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hne)
          have hF2_par' : F2_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ k) * F2_t := by
            rw [hF2_par, pow_add]; norm_num
          rw [hpar_kill _ hpar, hpar_kill _ hF2_par', Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F_t.natDegree < k + 1)]
          ring
        · have hmk : m = k := by omega
          subst m
          have hF_c : F_t.coeff k = F_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hF_deg]
          rw [hF2_sub', hF_c]
          dsimp only [c2, c0, projCoeffE]
          field_simp [ne_of_gt hF2_lc, ne_of_gt hF_lc]; ring
  have hT_eq : T = Polynomial.C c2 * F2 + Polynomial.C c0 * F + Rem := by dsimp only [Rem]; ring
  have hRem_orth : polyInt01 (weightA ^ i * F * Rem) = 0 := by
    by_cases hk0 : k = 0
    · have hRt0 : tPoly Rem = 0 := by ext m; exact hzero_ge m (by omega)
      have hRem0 : Rem = 0 := tPoly_injective (by rw [hRt0]; unfold tPoly; simp)
      rw [hRem0, mul_zero, polyInt01_zero]
    · apply polyInt01_weightA_shiftLeg_deriv_orth_lt i k Rem
      rw [← tPoly_natDegree]
      by_cases hR0 : tPoly Rem = 0
      · rw [hR0, Polynomial.natDegree_zero]; omega
      · by_contra hge; push Not at hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hR0 (hzero_ge _ hge)
  have hF2_orth : polyInt01 (weightA ^ i * F * F2) = 0 := by
    have hcomm : weightA ^ i * F * F2 = weightA ^ i * F2 * F := by ring
    rw [hcomm]
    exact polyInt01_weightA_shiftLeg_deriv_orth_lt i (k + 2) F (by
      rw [← tPoly_natDegree]; change F_t.natDegree < k + 2; omega)
  conv_lhs => rw [hT_eq]
  rw [mul_add, mul_add, polyInt01_add, polyInt01_add, hRem_orth, add_zero]
  have h1 : weightA ^ i * F * (Polynomial.C c2 * F2) = Polynomial.C c2 * (weightA ^ i * F * F2) := by ring
  have h2 : weightA ^ i * F * (Polynomial.C c0 * F) = Polynomial.C c0 * (weightA ^ i * F * F) := by ring
  rw [h1, h2, polyInt01_C_mul, polyInt01_C_mul, hF2_orth, mul_zero, zero_add]

/-- Positivity of the quartic polynomial `D(d, z)` in `eq:L8` for `d + z ≥ 2`. -/
lemma neighbor_Ddz_pos (d z : ℕ) (hdz : 2 ≤ d + z) :
    (0 : ℚ) <
      (-24 + 6 * (d : ℚ) + 79 * (d : ℚ) ^ 2 + 62 * (d : ℚ) ^ 3 + 13 * (d : ℚ) ^ 4) +
      (z : ℚ) * (-34 + 187 * (d : ℚ) + 209 * (d : ℚ) ^ 2 + 54 * (d : ℚ) ^ 3) +
      (z : ℚ) ^ 2 * (124 + 221 * (d : ℚ) + 81 * (d : ℚ) ^ 2) +
      (z : ℚ) ^ 3 * (74 + 52 * (d : ℚ)) +
      12 * (z : ℚ) ^ 4 := by
  by_cases hd0 : d = 0
  · subst hd0
    have hz2 : (2 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (show 2 ≤ z by omega)
    norm_num
    nlinarith [sq_nonneg ((z : ℚ) - 2), pow_nonneg (by linarith : (0 : ℚ) ≤ (z : ℚ)) 3,
      pow_nonneg (by linarith : (0 : ℚ) ≤ (z : ℚ)) 4]
  · have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hz0 : (0 : ℚ) ≤ (z : ℚ) := Nat.cast_nonneg z
    have hc0 : (0 : ℚ) < -24 + 6 * (d : ℚ) + 79 * (d : ℚ) ^ 2 + 62 * (d : ℚ) ^ 3 + 13 * (d : ℚ) ^ 4 := by
      nlinarith [sq_nonneg ((d : ℚ) - 1)]
    have hc1 : (0 : ℚ) < -34 + 187 * (d : ℚ) + 209 * (d : ℚ) ^ 2 + 54 * (d : ℚ) ^ 3 := by
      nlinarith [sq_nonneg ((d : ℚ) - 1)]
    have hc2 : (0 : ℚ) < 124 + 221 * (d : ℚ) + 81 * (d : ℚ) ^ 2 := by positivity
    have hc3 : (0 : ℚ) < 74 + 52 * (d : ℚ) := by positivity
    nlinarith [sq_nonneg (z : ℚ), mul_nonneg hz0 (le_of_lt hc1),
      mul_nonneg (sq_nonneg (z : ℚ)) (le_of_lt hc2),
      mul_nonneg (pow_nonneg hz0 3) (le_of_lt hc3), pow_nonneg hz0 4]

/-- Rational algebraic identity `eq:L8` of Lemma 9 (`paper.tex` line 501). -/
lemma neighbor_L8_alg (p d z : ℕ) (hp_eq : p = d + z + 1) (hp3 : 3 ≤ p)
    (F G Hz : ℚ) (hF_ne : F ≠ 0) :
    ((G / 2 - (((d * (d - 1) : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G -
        (z : ℚ) * (((d : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G) +
      (((d + 2) * (d + 1) : ℕ) : ℚ) / (2 * ((2 * p + 3 : ℕ) : ℚ)) *
        (G / 2 + (z : ℚ) * G / (2 * ((d + 1 : ℕ) : ℚ)))) /
      (2 * ((d + 1 : ℕ) : ℚ) * F) *
      ((((p + z + 1 : ℕ) : ℚ) * ((d + 1 : ℕ) : ℚ)) * Hz) +
    ((((d : ℚ) * G / 4 + (((d : ℚ) * ((d - 1) * (d - 2) : ℕ)) / (16 * ((2 * p - 3 : ℕ) : ℚ))) * G) +
        (z : ℚ) * ((5 * G / (4 * ((d + 1 : ℕ) : ℚ)) + (d : ℚ) * G / (8 * ((2 * p - 3 : ℕ) : ℚ))) +
          (G / 2 + (((d * (d - 1) : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G)) +
        ((3 * z * (z - 1) : ℕ) : ℚ) * (G / (8 * ((d + 1 : ℕ) : ℚ)) + (d : ℚ) * G / (16 * ((2 * p - 3 : ℕ) : ℚ)))) +
      (((d + 1 + 2) * (d + 1 + 1) : ℕ) : ℚ) / (2 * ((2 * p + 3 : ℕ) : ℚ)) *
        (-((d : ℚ) * G / 8) - (z : ℚ) * G / (4 * ((d + 1 : ℕ) : ℚ)) -
          (z : ℚ) * G / 2 - ((3 * z * (z - 1) : ℕ) : ℚ) * G / (8 * ((d + 1 : ℕ) : ℚ)))) / F * Hz =
    (G * Hz / F) *
      (((-24 + 6 * (d : ℚ) + 79 * (d : ℚ) ^ 2 + 62 * (d : ℚ) ^ 3 + 13 * (d : ℚ) ^ 4) +
        (z : ℚ) * (-34 + 187 * (d : ℚ) + 209 * (d : ℚ) ^ 2 + 54 * (d : ℚ) ^ 3) +
        (z : ℚ) ^ 2 * (124 + 221 * (d : ℚ) + 81 * (d : ℚ) ^ 2) +
        (z : ℚ) ^ 3 * (74 + 52 * (d : ℚ)) +
        12 * (z : ℚ) ^ 4) /
      (8 * ((d + 1 : ℕ) : ℚ) * ((2 * p - 3 : ℕ) : ℚ) * ((2 * p + 3 : ℕ) : ℚ))) := by
  have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hp3m_ne : ((2 * p - 3 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp3p_ne : ((2 * p + 3 : ℕ) : ℚ) ≠ 0 := by positivity
  have hp_cast : (p : ℚ) = (d : ℚ) + (z : ℚ) + 1 := by exact_mod_cast hp_eq
  have h2pm3 : ((2 * p - 3 : ℕ) : ℚ) = 2 * (p : ℚ) - 3 := by
    have h : (2 * p - 3) + 3 = 2 * p := by omega
    have hr : ((2 * p - 3 : ℕ) : ℚ) + 3 = 2 * (p : ℚ) := by exact_mod_cast h
    linarith
  have hd_prod1 : (((d * (d - 1) : ℕ) : ℚ)) = (d : ℚ) * ((d : ℚ) - 1) := by
    cases d with | zero => simp | succ d' => push_cast; ring
  have hd_prod2 : ((d : ℚ) * (((d - 1) * (d - 2) : ℕ) : ℚ)) = (d : ℚ) * ((d : ℚ) - 1) * ((d : ℚ) - 2) := by
    cases d with
    | zero => simp
    | succ d' => cases d' with | zero => simp | succ d'' => push_cast; ring
  have hz_prod : ((3 * z * (z - 1) : ℕ) : ℚ) = 3 * (z : ℚ) * ((z : ℚ) - 1) := by
    cases z with | zero => simp | succ z' => push_cast; ring
  rw [hd_prod1, hd_prod2, hz_prod]
  field_simp [hF_ne, hd1_ne, hp3m_ne, hp3p_ne]
  push_cast
  rw [h2pm3, hp_cast]
  ring

/-- Shared derivative properties of `g = L_{p-1}` in `t`-coordinates for Lemma 9. -/
lemma neighbor_g_deriv_props (p z d : ℕ) (hp_eq : p = d + z + 1) :
    let g := shiftLeg (p - 1)
    let gz_t := tPoly (Polynomial.derivative^[z] g)
    let gzm1_t := tPoly (Polynomial.derivative^[z - 1] g)
    let gj_t := tPoly (Polynomial.derivative^[z + 1] g)
    let G := gz_t.leadingCoeff
    gz_t.natDegree = d ∧
    0 < G ∧
    gz_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ d) * gz_t ∧
    (2 ≤ d → gz_t.coeff (d - 2) = -(((d * (d - 1) : ℕ) : ℚ) / (2 * ((2 * (p - 1) - 1 : ℕ) : ℚ))) * G) ∧
    (1 ≤ z →
      gzm1_t.natDegree = d + 1 ∧
      gzm1_t.leadingCoeff = G / (2 * ((d + 1 : ℕ) : ℚ)) ∧
      gzm1_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d + 1)) * gzm1_t ∧
      (1 ≤ d → gzm1_t.coeff (d - 1) =
        -(((d + 1) * d : ℕ) : ℚ) / (2 * ((2 * p - 3 : ℕ) : ℚ)) * (G / (2 * ((d + 1 : ℕ) : ℚ))))) ∧
    (d = 0 → gj_t = 0) ∧
    (1 ≤ d → gj_t.natDegree = d - 1 ∧
      gj_t.leadingCoeff = 2 * (d : ℚ) * G ∧
      gj_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d - 1)) * gj_t ∧
      (3 ≤ d → gj_t.coeff (d - 3) =
        -(((d - 1) * (d - 2) : ℕ) : ℚ) / (2 * ((2 * p - 3 : ℕ) : ℚ)) * (2 * (d : ℚ) * G))) := by
  intro g gz_t gzm1_t gj_t G
  rcases tPoly_shiftLeg_deriv_props (p - 1) z (by omega) with ⟨hgz_deg, hG_pos, hgz_par, hgz_sub⟩
  rw [show p - 1 - z = d by omega] at hgz_deg hgz_par hgz_sub
  change gz_t.natDegree = d at hgz_deg
  change 0 < G at hG_pos
  change gz_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ d) * gz_t at hgz_par
  change 2 ≤ d → gz_t.coeff (d - 2) = -(((d * (d - 1) : ℕ) : ℚ) / (2 * ((2 * (p - 1) - 1 : ℕ) : ℚ))) * G at hgz_sub
  refine ⟨hgz_deg, hG_pos, hgz_par, hgz_sub, ?_, ?_, ?_⟩
  · intro hz1
    rcases tPoly_shiftLeg_deriv_props (p - 1) (z - 1) (by omega) with ⟨hdeg, _, hpar, hsub⟩
    rw [show p - 1 - (z - 1) = d + 1 by omega] at hdeg hpar hsub
    change gzm1_t.natDegree = d + 1 at hdeg
    change gzm1_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d + 1)) * gzm1_t at hpar
    change 2 ≤ d + 1 → gzm1_t.coeff (d + 1 - 2) = _ at hsub
    have hG_rel : G = 2 * ((d + 1 : ℕ) : ℚ) * gzm1_t.leadingCoeff := by
      have hd : gz_t = Polynomial.C 2 * Polynomial.derivative gzm1_t := by
        dsimp only [gz_t, gzm1_t]
        conv_lhs => rw [show z = (z - 1) + 1 by omega]
        rw [Function.iterate_succ_apply', tPoly_deriv]
      dsimp only [G]; rw [hd, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hlc_d : (Polynomial.derivative gzm1_t).leadingCoeff = ((d + 1 : ℕ) : ℚ) * gzm1_t.leadingCoeff := by
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_derivative, hdeg,
            show d + 1 - 1 = d by omega, Polynomial.coeff_derivative]
        have hcf : gzm1_t.coeff (d + 1) = gzm1_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg]
        have hcast : ((d : ℕ) : ℚ) + 1 = ((d + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [hcf, hcast, mul_comm]
      rw [hlc_d]; ring
    have hlc_eq : gzm1_t.leadingCoeff = G / (2 * ((d + 1 : ℕ) : ℚ)) := by
      have hne : (2 * ((d + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      field_simp [hne]; linarith
    refine ⟨hdeg, hlc_eq, hpar, fun hd1 => ?_⟩
    have hs := hsub (by omega)
    rw [show d + 1 - 2 = d - 1 by omega, show d + 1 - 1 = d by omega,
        show 2 * (p - 1) - 1 = 2 * p - 3 by omega, hlc_eq] at hs
    simpa [neg_div] using hs
  · intro hd0
    dsimp only [gj_t, g]
    rw [iterate_derivative_eq_zero_of_natDegree_lt _ _ (by rw [shiftLeg_natDegree]; omega)]
    unfold tPoly; simp
  · intro hd1
    rcases tPoly_shiftLeg_deriv_props (p - 1) (z + 1) (by omega) with ⟨hdeg, _, hpar, hsub⟩
    rw [show p - 1 - (z + 1) = d - 1 by omega] at hdeg hpar hsub
    change gj_t.natDegree = d - 1 at hdeg
    change gj_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d - 1)) * gj_t at hpar
    change 2 ≤ d - 1 → gj_t.coeff (d - 1 - 2) = _ at hsub
    have hlc_eq : gj_t.leadingCoeff = 2 * (d : ℚ) * G := by
      have hd : gj_t = Polynomial.C 2 * Polynomial.derivative gz_t := by
        dsimp only [gj_t, gz_t]; rw [Function.iterate_succ_apply', tPoly_deriv]
      rw [hd, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hlc_d : (Polynomial.derivative gz_t).leadingCoeff = (d : ℚ) * G := by
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_derivative, hgz_deg,
            Polynomial.coeff_derivative, show d - 1 + 1 = d by omega]
        have hcf : gz_t.coeff d = G := by rw [← hgz_deg]; rfl
        have hcast : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
        rw [hcf, hcast]; ring
      rw [hlc_d]; ring
    refine ⟨hdeg, hlc_eq, hpar, fun hd3 => ?_⟩
    have hs := hsub (by omega)
    rw [show d - 1 - 2 = d - 3 by omega, show d - 1 - 1 = d - 2 by omega,
        show 2 * (p - 1) - 1 = 2 * p - 3 by omega, hlc_eq] at hs
    simpa [neg_div] using hs

/-- Degree, parity, and leading/subleading `t`-coefficients of `R` in Lemma 9. -/
lemma neighbor_R_props (p z d : ℕ) (hp : 3 ≤ p) (hp_eq : p = d + z + 1) :
    let g := shiftLeg (p - 1)
    let t : Polynomial ℚ := 2 * Polynomial.X - 1
    let R : Polynomial ℚ := Polynomial.C (1 / 2 : ℚ) * (1 + t ^ 2) * Polynomial.derivative^[z] g +
      if z = 0 then 0 else Polynomial.C (z : ℚ) * t * Polynomial.derivative^[z - 1] g
    let G := (tPoly (Polynomial.derivative^[z] g)).leadingCoeff
    (tPoly R).natDegree ≤ d + 2 ∧
    (tPoly R).comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ d) * tPoly R ∧
    (tPoly R).coeff (d + 2) = G / 2 + (z : ℚ) * G / (2 * ((d + 1 : ℕ) : ℚ)) ∧
    (tPoly R).coeff d =
      G / 2 - (((d * (d - 1) : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G -
      (z : ℚ) * (((d : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G := by
  intro g t R G
  let gz_t := tPoly (Polynomial.derivative^[z] g)
  let gzm1_t := tPoly (Polynomial.derivative^[z - 1] g)
  rcases neighbor_g_deriv_props p z d hp_eq with ⟨hgz_deg, _, hgz_par, hgz_sub, hgzm1, _, _⟩
  change gz_t.natDegree = d at hgz_deg
  change gz_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ d) * gz_t at hgz_par
  change 2 ≤ d → gz_t.coeff (d - 2) = -(((d * (d - 1) : ℕ) : ℚ) / (2 * ((2 * (p - 1) - 1 : ℕ) : ℚ))) * G at hgz_sub
  change 1 ≤ z → gzm1_t.natDegree = d + 1 ∧ gzm1_t.leadingCoeff = G / (2 * ((d + 1 : ℕ) : ℚ)) ∧
    gzm1_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d + 1)) * gzm1_t ∧
    (1 ≤ d → gzm1_t.coeff (d - 1) =
      -(((d + 1) * d : ℕ) : ℚ) / (2 * ((2 * p - 3 : ℕ) : ℚ)) * (G / (2 * ((d + 1 : ℕ) : ℚ)))) at hgzm1
  have ht_eq : tPoly t = Polynomial.X := tPoly_t
  have hRt : tPoly R =
      Polynomial.C (1 / 2 : ℚ) * (1 + Polynomial.X ^ 2) * gz_t +
      if z = 0 then 0 else Polynomial.C (z : ℚ) * Polynomial.X * gzm1_t := by
    dsimp only [R, gz_t, gzm1_t]
    rw [tPoly_add, tPoly_mul, tPoly_mul, tPoly_C, tPoly_add]
    have h1 : tPoly (1 : Polynomial ℚ) = 1 := by unfold tPoly; simp
    have hsq : tPoly (t ^ 2) = Polynomial.X ^ 2 := by rw [sq, tPoly_mul, ht_eq, sq]
    rw [h1, hsq]
    by_cases hz0 : z = 0
    · simp [hz0]; unfold tPoly; simp
    · simp only [hz0, ↓reduceIte, tPoly_mul, tPoly_C, ht_eq]
  have hRt_deg : (tPoly R).natDegree ≤ d + 2 := by
    rw [hRt]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : (Polynomial.C (1 / 2 : ℚ) * (1 + Polynomial.X ^ 2)).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_add_le _ _) (by simp))
      omega
    · by_cases hz0 : z = 0
      · simp [hz0]
      · rw [ite_eq_right hz0]
        have hd1 := (hgzm1 (by omega)).1
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 : (Polynomial.C (z : ℚ) * Polynomial.X).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        omega
  have hRt_par : (tPoly R).comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ d) * tPoly R := by
    rw [hRt, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_sq, hgz_par]
    by_cases hz0 : z = 0
    · simp [hz0]; ring
    · rw [ite_eq_right hz0, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          (hgzm1 (by omega)).2.2.1, pow_succ (-1 : ℚ) d, map_mul]; simp; ring
  have hc_gz_d : gz_t.coeff d = G := by dsimp only [G]; rw [Polynomial.leadingCoeff, hgz_deg]
  have hc_gz_dm2 : (if 2 ≤ d then gz_t.coeff (d - 2) else 0) =
      -(((d * (d - 1) : ℕ) : ℚ) / (2 * ((2 * p - 3 : ℕ) : ℚ))) * G := by
    by_cases hd2 : 2 ≤ d
    · rw [ite_eq_left hd2]; have hs := hgz_sub hd2; rwa [show 2 * (p - 1) - 1 = 2 * p - 3 by omega] at hs
    · rw [ite_eq_right hd2]
      have h0 : d * (d - 1) = 0 := by rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> rfl
      rw [h0]; simp
  have hc_X2_mul : ∀ (P : Polynomial ℚ) (m : ℕ), (Polynomial.X ^ 2 * P).coeff m = if 2 ≤ m then P.coeff (m - 2) else 0 :=
    fun P m => Polynomial.coeff_X_pow_mul' P 2 m
  have hc_X1_mul : ∀ (P : Polynomial ℚ) (m : ℕ), (Polynomial.X * P).coeff m = if 1 ≤ m then P.coeff (m - 1) else 0 := by
    intro P m; cases m with | zero => simp | succ m' => simp [Polynomial.coeff_X_mul]
  refine ⟨hRt_deg, hRt_par, ?_, ?_⟩
  · rw [hRt, Polynomial.coeff_add]
    have h1 : (Polynomial.C (1 / 2 : ℚ) * (1 + Polynomial.X ^ 2) * gz_t).coeff (d + 2) = G / 2 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : gz_t.natDegree < d + 2),
          hc_X2_mul, ite_eq_left (by omega), show d + 2 - 2 = d by omega, hc_gz_d]; ring
    have h2 : (if z = 0 then (0 : Polynomial ℚ) else Polynomial.C (z : ℚ) * Polynomial.X * gzm1_t).coeff (d + 2) =
        (z : ℚ) * G / (2 * ((d + 1 : ℕ) : ℚ)) := by
      by_cases hz0 : z = 0
      · simp [hz0]
      · rw [ite_eq_right hz0, mul_assoc, Polynomial.coeff_C_mul, hc_X1_mul, ite_eq_left (by omega),
            show d + 2 - 1 = d + 1 by omega]
        rcases hgzm1 (by omega) with ⟨hd, hlc, _, _⟩
        have hc : gzm1_t.coeff (d + 1) = gzm1_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hd]
        rw [hc, hlc]; ring
    rw [h1, h2]
  · rw [hRt, Polynomial.coeff_add]
    have h1 : (Polynomial.C (1 / 2 : ℚ) * (1 + Polynomial.X ^ 2) * gz_t).coeff d =
        G / 2 - (((d * (d - 1) : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G := by
      rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add, hc_gz_d,
          hc_X2_mul, hc_gz_dm2]; ring
    have h2 : (if z = 0 then (0 : Polynomial ℚ) else Polynomial.C (z : ℚ) * Polynomial.X * gzm1_t).coeff d =
        -(z : ℚ) * (((d : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G := by
      by_cases hz0 : z = 0
      · simp [hz0]
      · rw [ite_eq_right hz0, mul_assoc, Polynomial.coeff_C_mul, hc_X1_mul]
        by_cases hd1 : 1 ≤ d
        · rw [ite_eq_left hd1, (hgzm1 (by omega)).2.2.2 hd1]
          have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hp3_ne : ((2 * p - 3 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast [Nat.cast_mul]; field_simp [hd1_ne, hp3_ne]; ring
        · have hd0 : d = 0 := by omega
          rw [hd0, ite_eq_right (by omega)]; norm_num
    rw [h1, h2]; ring

/-- Degree, parity, and leading/subleading `t`-coefficients of `S` in Lemma 9. -/
lemma neighbor_S_props (p z d : ℕ) (hp : 3 ≤ p) (hp_eq : p = d + z + 1) :
    let g := shiftLeg (p - 1)
    let t : Polynomial ℚ := 2 * Polynomial.X - 1
    let S : Polynomial ℚ := -(weightA ^ 2 * Polynomial.derivative^[z + 1] g) +
      (if z = 0 then 0 else
        Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - t ^ 2) * Polynomial.derivative^[z - 1] g +
          Polynomial.C 2 * weightA * t * Polynomial.derivative^[z] g)) +
      (if z ≤ 1 then 0 else
        Polynomial.C ((3 * z * (z - 1) : ℕ) : ℚ) * weightA * Polynomial.derivative^[z - 1] g)
    let G := (tPoly (Polynomial.derivative^[z] g)).leadingCoeff
    (tPoly S).natDegree ≤ (d + 1) + 2 ∧
    (tPoly S).comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d + 1)) * tPoly S ∧
    (tPoly S).coeff (d + 3) =
      -((d : ℚ) * G / 8) - (z : ℚ) * G / (4 * ((d + 1 : ℕ) : ℚ)) -
      (z : ℚ) * G / 2 - ((3 * z * (z - 1) : ℕ) : ℚ) * G / (8 * ((d + 1 : ℕ) : ℚ)) ∧
    (tPoly S).coeff (d + 1) =
      ((d : ℚ) * G / 4 + (((d : ℚ) * ((d - 1) * (d - 2) : ℕ)) / (16 * ((2 * p - 3 : ℕ) : ℚ))) * G) +
      (z : ℚ) * ((5 * G / (4 * ((d + 1 : ℕ) : ℚ)) + (d : ℚ) * G / (8 * ((2 * p - 3 : ℕ) : ℚ))) +
        (G / 2 + (((d * (d - 1) : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G)) +
      ((3 * z * (z - 1) : ℕ) : ℚ) * (G / (8 * ((d + 1 : ℕ) : ℚ)) + (d : ℚ) * G / (16 * ((2 * p - 3 : ℕ) : ℚ))) := by
  intro g t S G
  let gz_t := tPoly (Polynomial.derivative^[z] g)
  let gzm1_t := tPoly (Polynomial.derivative^[z - 1] g)
  let gj_t := tPoly (Polynomial.derivative^[z + 1] g)
  rcases neighbor_g_deriv_props p z d hp_eq with ⟨hgz_deg, _, hgz_par, hgz_sub, hgzm1, hgj0, hgj1⟩
  change gz_t.natDegree = d at hgz_deg
  change gz_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ d) * gz_t at hgz_par
  change 2 ≤ d → gz_t.coeff (d - 2) = -(((d * (d - 1) : ℕ) : ℚ) / (2 * ((2 * (p - 1) - 1 : ℕ) : ℚ))) * G at hgz_sub
  change 1 ≤ z → gzm1_t.natDegree = d + 1 ∧ gzm1_t.leadingCoeff = G / (2 * ((d + 1 : ℕ) : ℚ)) ∧
    gzm1_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d + 1)) * gzm1_t ∧
    (1 ≤ d → gzm1_t.coeff (d - 1) =
      -(((d + 1) * d : ℕ) : ℚ) / (2 * ((2 * p - 3 : ℕ) : ℚ)) * (G / (2 * ((d + 1 : ℕ) : ℚ)))) at hgzm1
  change d = 0 → gj_t = 0 at hgj0
  change 1 ≤ d → gj_t.natDegree = d - 1 ∧ gj_t.leadingCoeff = 2 * (d : ℚ) * G ∧
    gj_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d - 1)) * gj_t ∧
    (3 ≤ d → gj_t.coeff (d - 3) =
      -(((d - 1) * (d - 2) : ℕ) : ℚ) / (2 * ((2 * p - 3 : ℕ) : ℚ)) * (2 * (d : ℚ) * G)) at hgj1
  have ht_eq : tPoly t = Polynomial.X := tPoly_t
  have hSt : tPoly S =
      -(Polynomial.C (1 / 16 : ℚ) * (1 - Polynomial.X ^ 2) ^ 2 * gj_t) +
      (if z = 0 then 0 else
        Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - Polynomial.X ^ 2) * gzm1_t +
          Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2) * Polynomial.X * gz_t)) +
      (if z ≤ 1 then 0 else
        Polynomial.C (((3 * z * (z - 1) : ℕ) : ℚ) / 4) * (1 - Polynomial.X ^ 2) * gzm1_t) := by
    dsimp only [S, gj_t, gzm1_t, gz_t]
    have h0 : tPoly 0 = 0 := by unfold tPoly; simp
    have h5 : tPoly (5 : Polynomial ℚ) = 5 := by unfold tPoly; simp
    have hsq : tPoly (t ^ 2) = Polynomial.X ^ 2 := by rw [sq, tPoly_mul, ht_eq, sq]
    have hAsq : tPoly (weightA ^ 2) = Polynomial.C (1 / 16 : ℚ) * (1 - Polynomial.X ^ 2) ^ 2 := by
      rw [sq, tPoly_mul, tPoly_weightA]
      have hre : Polynomial.C (1 / 4 : ℚ) * (1 - Polynomial.X ^ 2) * (Polynomial.C (1 / 4 : ℚ) * (1 - Polynomial.X ^ 2)) =
          (Polynomial.C (1 / 4 : ℚ) * Polynomial.C (1 / 4 : ℚ)) * (1 - Polynomial.X ^ 2) ^ 2 := by ring
      rw [hre, ← map_mul]; norm_num
    rw [tPoly_add, tPoly_add]
    have hp1 : tPoly (-(weightA ^ 2 * Polynomial.derivative^[z + 1] g)) =
        -(Polynomial.C (1 / 16 : ℚ) * (1 - Polynomial.X ^ 2) ^ 2 * gj_t) := by
      have : -(weightA ^ 2 * Polynomial.derivative^[z + 1] g) =
          Polynomial.C (-1 : ℚ) * (weightA ^ 2 * Polynomial.derivative^[z + 1] g) := by simp
      rw [this, tPoly_mul, tPoly_C, tPoly_mul, hAsq, map_neg, map_one]; ring
    have hp2 : tPoly (if z = 0 then 0 else
          Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - t ^ 2) * Polynomial.derivative^[z - 1] g +
            Polynomial.C 2 * weightA * t * Polynomial.derivative^[z] g)) =
        if z = 0 then 0 else
          Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - Polynomial.X ^ 2) * gzm1_t +
            Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2) * Polynomial.X * gz_t) := by
      by_cases hz0 : z = 0
      · simp [hz0, h0]
      · simp only [hz0, ↓reduceIte, tPoly_mul, tPoly_add, tPoly_sub, tPoly_C, ht_eq, tPoly_weightA, h5, hsq]
        have h24 : Polynomial.C (2 : ℚ) * Polynomial.C (1 / 4 : ℚ) = Polynomial.C (1 / 2 : ℚ) := by
          rw [← map_mul]; norm_num
        rw [← mul_assoc (Polynomial.C 2), h24]
    have hp3 : tPoly (if z ≤ 1 then 0 else
          Polynomial.C ((3 * z * (z - 1) : ℕ) : ℚ) * weightA * Polynomial.derivative^[z - 1] g) =
        if z ≤ 1 then 0 else
          Polynomial.C (((3 * z * (z - 1) : ℕ) : ℚ) / 4) * (1 - Polynomial.X ^ 2) * gzm1_t := by
      by_cases hz1 : z ≤ 1
      · simp [hz1, h0]
      · simp only [hz1, ↓reduceIte, tPoly_mul, tPoly_C, tPoly_weightA]
        rw [← mul_assoc (Polynomial.C ((3 * z * (z - 1) : ℕ) : ℚ)), ← map_mul]
        congr 2; congr 1; ring
    rw [hp1, hp2, hp3]
  have hSt_deg : (tPoly S).natDegree ≤ (d + 1) + 2 := by
    rw [hSt]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)) ?_)
    · rw [Polynomial.natDegree_neg]
      by_cases hd0 : d = 0
      · rw [hgj0 hd0, mul_zero, Polynomial.natDegree_zero]; omega
      · have h1 := (hgj1 (by omega)).1
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h2 : (Polynomial.C (1 / 16 : ℚ) * (1 - Polynomial.X ^ 2) ^ 2).natDegree ≤ 4 := by
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_pow_le ?_)
          have : (1 - Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≤ 2 :=
            le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
          omega
        omega
    · by_cases hz0 : z = 0
      · simp [hz0]
      · rw [ite_eq_right hz0]
        have h1 := (hgzm1 (by omega)).1
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_))
        · refine le_trans Polynomial.natDegree_mul_le ?_
          have h2 : (Polynomial.C (1 / 2 : ℚ) * (5 - Polynomial.X ^ 2)).natDegree ≤ 2 :=
            le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_sub_le _ _) (by simp))
          omega
        · refine le_trans Polynomial.natDegree_mul_le ?_
          have h2 : (Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2) * Polynomial.X).natDegree ≤ 3 :=
            le_trans Polynomial.natDegree_mul_le (by
              have h3 : (Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2)).natDegree ≤ 2 :=
                le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_sub_le _ _) (by simp))
              rw [Polynomial.natDegree_X]; omega)
          omega
    · by_cases hz1 : z ≤ 1
      · simp [hz1]
      · rw [ite_eq_right hz1]
        have h1 := (hgzm1 (by omega)).1
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h2 : (Polynomial.C (((3 * z * (z - 1) : ℕ) : ℚ) / 4) * (1 - Polynomial.X ^ 2)).natDegree ≤ 2 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_sub_le _ _) (by simp))
        omega
  have hSt_par : (tPoly S).comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d + 1)) * tPoly S := by
    rw [hSt, Polynomial.add_comp, Polynomial.add_comp, Polynomial.neg_comp, Polynomial.mul_comp,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_sq]
    have hgj_par : gj_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d + 1)) * gj_t := by
      by_cases hd0 : d = 0
      · rw [hgj0 hd0]; simp
      · rw [(hgj1 (by omega)).2.2.1]
        congr 1; congr 1
        have : d + 1 = (d - 1) + 2 := by omega
        rw [this, pow_add]; norm_num
    rw [hgj_par]
    by_cases hz0 : z = 0
    · simp [hz0]; ring
    · rw [ite_eq_right hz0, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
          Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
          Polynomial.ofNat_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_sq,
          Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_sq,
          (hgzm1 (by omega)).2.2.1, hgz_par]
      by_cases hz1 : z ≤ 1
      · rw [ite_eq_left hz1, Polynomial.zero_comp, pow_succ (-1 : ℚ) d, map_mul]; simp; ring
      · rw [ite_eq_right hz1, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_sq,
            (hgzm1 (by omega)).2.2.1, pow_succ (-1 : ℚ) d, map_mul]; simp; ring
  have hc_gz_d : gz_t.coeff d = G := by dsimp only [G]; rw [Polynomial.leadingCoeff, hgz_deg]
  have hc_gz_dm2 : (if 2 ≤ d then gz_t.coeff (d - 2) else 0) =
      -(((d * (d - 1) : ℕ) : ℚ) / (2 * ((2 * p - 3 : ℕ) : ℚ))) * G := by
    by_cases hd2 : 2 ≤ d
    · rw [ite_eq_left hd2]; have hs := hgz_sub hd2; rwa [show 2 * (p - 1) - 1 = 2 * p - 3 by omega] at hs
    · rw [ite_eq_right hd2]
      have h0 : d * (d - 1) = 0 := by rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> rfl
      rw [h0]; simp
  have hc_X2_mul : ∀ (P : Polynomial ℚ) (m : ℕ), (Polynomial.X ^ 2 * P).coeff m = if 2 ≤ m then P.coeff (m - 2) else 0 :=
    fun P m => Polynomial.coeff_X_pow_mul' P 2 m
  have hc_X1_mul : ∀ (P : Polynomial ℚ) (m : ℕ), (Polynomial.X * P).coeff m = if 1 ≤ m then P.coeff (m - 1) else 0 := by
    intro P m; cases m with | zero => simp | succ m' => simp [Polynomial.coeff_X_mul]
  have hc_X3_mul : ∀ (P : Polynomial ℚ) (m : ℕ), (Polynomial.X ^ 3 * P).coeff m = if 3 ≤ m then P.coeff (m - 3) else 0 :=
    fun P m => Polynomial.coeff_X_pow_mul' P 3 m
  have hc_X4_mul : ∀ (P : Polynomial ℚ) (m : ℕ), (Polynomial.X ^ 4 * P).coeff m = if 4 ≤ m then P.coeff (m - 4) else 0 :=
    fun P m => Polynomial.coeff_X_pow_mul' P 4 m
  refine ⟨hSt_deg, hSt_par, ?_, ?_⟩
  · rw [hSt, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_neg]
    have h1 : (Polynomial.C (1 / 16 : ℚ) * (1 - Polynomial.X ^ 2) ^ 2 * gj_t).coeff (d + 3) = (d : ℚ) * G / 8 := by
      by_cases hd0 : d = 0
      · rw [hgj0 hd0, mul_zero, Polynomial.coeff_zero, hd0]; norm_num
      · rcases hgj1 (by omega) with ⟨hdeg, hlc, _, _⟩
        have hexp : Polynomial.C (1 / 16 : ℚ) * (1 - Polynomial.X ^ 2) ^ 2 * gj_t =
            Polynomial.C (1 / 16 : ℚ) * (gj_t - Polynomial.C 2 * (Polynomial.X ^ 2 * gj_t) + Polynomial.X ^ 4 * gj_t) := by
          simp only [map_ofNat]; ring
        rw [hexp, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : gj_t.natDegree < d + 3),
            hc_X2_mul, ite_eq_left (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : gj_t.natDegree < d + 3 - 2),
            hc_X4_mul, ite_eq_left (by omega), show d + 3 - 4 = d - 1 by omega]
        have hc : gj_t.coeff (d - 1) = gj_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg]
        rw [hc, hlc]; ring
    have h2 : (if z = 0 then (0 : Polynomial ℚ) else
          Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - Polynomial.X ^ 2) * gzm1_t +
            Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2) * Polynomial.X * gz_t)).coeff (d + 3) =
        -((z : ℚ) * G / (4 * ((d + 1 : ℕ) : ℚ))) - (z : ℚ) * G / 2 := by
      by_cases hz0 : z = 0
      · simp [hz0]
      · rw [ite_eq_right hz0, Polynomial.coeff_C_mul, Polynomial.coeff_add]
        rcases hgzm1 (by omega) with ⟨hdeg1, hlc1, _, _⟩
        have ha : (Polynomial.C (1 / 2 : ℚ) * (5 - Polynomial.X ^ 2) * gzm1_t).coeff (d + 3) =
            -(G / (4 * ((d + 1 : ℕ) : ℚ))) := by
          have hexp : Polynomial.C (1 / 2 : ℚ) * (5 - Polynomial.X ^ 2) * gzm1_t =
              Polynomial.C (1 / 2 : ℚ) * (Polynomial.C 5 * gzm1_t - Polynomial.X ^ 2 * gzm1_t) := by
            simp only [map_ofNat]; ring
          rw [hexp, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : gzm1_t.natDegree < d + 3),
              hc_X2_mul, ite_eq_left (by omega), show d + 3 - 2 = d + 1 by omega]
          have hc : gzm1_t.coeff (d + 1) = gzm1_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg1]
          rw [hc, hlc1]; ring
        have hb : (Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2) * Polynomial.X * gz_t).coeff (d + 3) = -(G / 2) := by
          have hexp : Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2) * Polynomial.X * gz_t =
              Polynomial.C (1 / 2 : ℚ) * (Polynomial.X * gz_t - Polynomial.X ^ 3 * gz_t) := by ring
          rw [hexp, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hc_X1_mul, ite_eq_left (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : gz_t.natDegree < d + 3 - 1),
              hc_X3_mul, ite_eq_left (by omega), show d + 3 - 3 = d by omega, hc_gz_d]; ring
        rw [ha, hb]; ring
    have h3 : (if z ≤ 1 then (0 : Polynomial ℚ) else
          Polynomial.C (((3 * z * (z - 1) : ℕ) : ℚ) / 4) * (1 - Polynomial.X ^ 2) * gzm1_t).coeff (d + 3) =
        -((3 * z * (z - 1) : ℕ) : ℚ) * G / (8 * ((d + 1 : ℕ) : ℚ)) := by
      by_cases hz1 : z ≤ 1
      · rw [ite_eq_left hz1, Polynomial.coeff_zero]
        have h0 : 3 * z * (z - 1) = 0 := by rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> rfl
        rw [h0]; norm_num
      · rw [ite_eq_right hz1, mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub]
        rcases hgzm1 (by omega) with ⟨hdeg1, hlc1, _, _⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : gzm1_t.natDegree < d + 3),
            hc_X2_mul, ite_eq_left (by omega), show d + 3 - 2 = d + 1 by omega]
        have hc : gzm1_t.coeff (d + 1) = gzm1_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg1]
        rw [hc, hlc1]; ring
    rw [h1, h2, h3]; ring
  · rw [hSt, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_neg]
    have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hp3_ne : ((2 * p - 3 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : -((Polynomial.C (1 / 16 : ℚ) * (1 - Polynomial.X ^ 2) ^ 2 * gj_t).coeff (d + 1)) =
        (d : ℚ) * G / 4 + (((d : ℚ) * ((d - 1) * (d - 2) : ℕ)) / (16 * ((2 * p - 3 : ℕ) : ℚ))) * G := by
      by_cases hd0 : d = 0
      · rw [hgj0 hd0, mul_zero, Polynomial.coeff_zero, hd0]; norm_num
      · rcases hgj1 (by omega) with ⟨hdeg, hlc, _, hsub⟩
        have hexp : Polynomial.C (1 / 16 : ℚ) * (1 - Polynomial.X ^ 2) ^ 2 * gj_t =
            Polynomial.C (1 / 16 : ℚ) * (gj_t - Polynomial.C 2 * (Polynomial.X ^ 2 * gj_t) + Polynomial.X ^ 4 * gj_t) := by
          simp only [map_ofNat]; ring
        rw [hexp, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : gj_t.natDegree < d + 1),
            hc_X2_mul, ite_eq_left (by omega), show d + 1 - 2 = d - 1 by omega]
        have hc : gj_t.coeff (d - 1) = gj_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg]
        rw [hc, hlc, hc_X4_mul]
        by_cases hd3 : 3 ≤ d
        · rw [ite_eq_left (by omega), show d + 1 - 4 = d - 3 by omega, hsub hd3]; ring
        · rw [ite_eq_right (by omega)]
          have h0 : (d - 1) * (d - 2) = 0 := by rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl <;> rfl
          rw [h0]; simp; ring
    have h2 : (if z = 0 then (0 : Polynomial ℚ) else
          Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - Polynomial.X ^ 2) * gzm1_t +
            Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2) * Polynomial.X * gz_t)).coeff (d + 1) =
        (z : ℚ) * ((5 * G / (4 * ((d + 1 : ℕ) : ℚ)) + (d : ℚ) * G / (8 * ((2 * p - 3 : ℕ) : ℚ))) +
          (G / 2 + (((d * (d - 1) : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G)) := by
      by_cases hz0 : z = 0
      · simp [hz0]
      · rw [ite_eq_right hz0, Polynomial.coeff_C_mul, Polynomial.coeff_add]
        rcases hgzm1 (by omega) with ⟨hdeg1, hlc1, _, hsub1⟩
        have ha : (Polynomial.C (1 / 2 : ℚ) * (5 - Polynomial.X ^ 2) * gzm1_t).coeff (d + 1) =
            5 * G / (4 * ((d + 1 : ℕ) : ℚ)) + (d : ℚ) * G / (8 * ((2 * p - 3 : ℕ) : ℚ)) := by
          have hexp : Polynomial.C (1 / 2 : ℚ) * (5 - Polynomial.X ^ 2) * gzm1_t =
              Polynomial.C (1 / 2 : ℚ) * (Polynomial.C 5 * gzm1_t - Polynomial.X ^ 2 * gzm1_t) := by
            simp only [map_ofNat]; ring
          rw [hexp, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hc : gzm1_t.coeff (d + 1) = gzm1_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg1]
          rw [hc, hlc1, hc_X2_mul]
          by_cases hd1 : 1 ≤ d
          · rw [ite_eq_left (by omega), show d + 1 - 2 = d - 1 by omega, hsub1 hd1]
            push_cast [Nat.cast_mul]; field_simp [hd1_ne, hp3_ne]; ring
          · have hd0 : d = 0 := by omega
            rw [hd0, ite_eq_right (by omega)]; norm_num; ring
        have hb : (Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2) * Polynomial.X * gz_t).coeff (d + 1) =
            G / 2 + (((d * (d - 1) : ℕ) : ℚ) / (4 * ((2 * p - 3 : ℕ) : ℚ))) * G := by
          have hexp : Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X ^ 2) * Polynomial.X * gz_t =
              Polynomial.C (1 / 2 : ℚ) * (Polynomial.X * gz_t - Polynomial.X ^ 3 * gz_t) := by ring
          rw [hexp, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hc_X1_mul, ite_eq_left (by omega),
              show d + 1 - 1 = d by omega, hc_gz_d, hc_X3_mul]
          have h32 : (if 3 ≤ d + 1 then gz_t.coeff (d + 1 - 3) else 0) =
              (if 2 ≤ d then gz_t.coeff (d - 2) else 0) := by
            by_cases hd2 : 2 ≤ d
            · rw [ite_eq_left (by omega), ite_eq_left hd2, show d + 1 - 3 = d - 2 by omega]
            · rw [ite_eq_right (by omega), ite_eq_right hd2]
          rw [h32, hc_gz_dm2]; ring
        rw [ha, hb]
    have h3 : (if z ≤ 1 then (0 : Polynomial ℚ) else
          Polynomial.C (((3 * z * (z - 1) : ℕ) : ℚ) / 4) * (1 - Polynomial.X ^ 2) * gzm1_t).coeff (d + 1) =
        ((3 * z * (z - 1) : ℕ) : ℚ) * (G / (8 * ((d + 1 : ℕ) : ℚ)) + (d : ℚ) * G / (16 * ((2 * p - 3 : ℕ) : ℚ))) := by
      by_cases hz1 : z ≤ 1
      · rw [ite_eq_left hz1, Polynomial.coeff_zero]
        have h0 : 3 * z * (z - 1) = 0 := by rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> rfl
        rw [h0]; norm_num
      · rw [ite_eq_right hz1, mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub]
        rcases hgzm1 (by omega) with ⟨hdeg1, hlc1, _, hsub1⟩
        have hc : gzm1_t.coeff (d + 1) = gzm1_t.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg1]
        rw [hc, hlc1, hc_X2_mul]
        by_cases hd1 : 1 ≤ d
        · rw [ite_eq_left (by omega), show d + 1 - 2 = d - 1 by omega, hsub1 hd1]
          push_cast [Nat.cast_mul]; field_simp [hd1_ne, hp3_ne]; ring
        · have hd0 : d = 0 := by omega
          rw [hd0, ite_eq_right (by omega)]; norm_num; ring
    rw [h1, h2, h3]

/-- **Lemma 9 (`lem:neighbor`, `eq:L7`-`eq:L8`)**: For every `p ≥ 3` and `N ≥ p + 1`,
`J_N(L_p(u) L_1(v), L_{p-1}(u) L_2(v)) > 0`! -/
theorem lem_neighbor_pos {p N : ℕ} (hp : 3 ≤ p) (hN : p + 1 ≤ N) :
    0 < J_N N (sepPoly (shiftLeg p) (shiftLeg 1)) (sepPoly (shiftLeg (p - 1)) (shiftLeg 2)) := by
  have hdeg1 : (shiftLeg p).natDegree + (shiftLeg 1).natDegree ≤ N := by
    rw [shiftLeg_natDegree, shiftLeg_natDegree]; omega
  have hdeg2 : (shiftLeg (p - 1)).natDegree + (shiftLeg 2).natDegree ≤ N := by
    rw [shiftLeg_natDegree, shiftLeg_natDegree]; omega
  rw [J_N_cov_expansion _ _ _ _ hdeg1 hdeg2]
  have hmin : min ((shiftLeg p).natDegree + (shiftLeg 1).natDegree)
      ((shiftLeg (p - 1)).natDegree + (shiftLeg 2).natDegree) = p + 1 := by
    rw [shiftLeg_natDegree, shiftLeg_natDegree, shiftLeg_natDegree, shiftLeg_natDegree]; omega
  rw [hmin]
  have h0 : polyInt01 (shiftLeg 1 * shiftLeg 2) = 0 := by rw [polyInt01_shiftLeg_orth]; simp
  rw [h0, mul_zero, zero_add]
  refine Finset.sum_pos ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjp1⟩
  have hden_pos : (0 : ℚ) < ((N.descFactorial j : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  refine div_pos ?_ hden_pos
  generalize hz_def : j - 1 = z
  have hj_eq : j = z + 1 := by omega
  rw [hj_eq]
  have hfz_pos : (0 : ℚ) < ((z.factorial : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  suffices hpos_mul : 0 < ((z.factorial : ℕ) : ℚ) * covCoeffSep (shiftLeg p) (shiftLeg 1) (shiftLeg (p - 1)) (shiftLeg 2) (z + 1) by
    exact (mul_pos_iff_of_pos_left hfz_pos).mp hpos_mul
  rw [covCoeffSep_neighbor_eq_RS p z]
  by_cases hzp : z = p
  · -- Top case `j = p + 1` (`z = p`): `f^{(p+1)} = 0`, `g^{(p+1)} = 0`, `g^{(p)} = 0`,
    -- leaving positive constant `f^{(p)} * g^{(p-1)} * polyInt01 (weightA^p * (p(5 - t^2)/2 + 3p(p-1) weightA))`!
    rw [hzp]
    have hf1 : Polynomial.derivative^[p + 1] (shiftLeg p) = 0 :=
      iterate_derivative_eq_zero_of_natDegree_lt _ _ (by rw [shiftLeg_natDegree]; omega)
    have hg1 : Polynomial.derivative^[p + 1] (shiftLeg (p - 1)) = 0 :=
      iterate_derivative_eq_zero_of_natDegree_lt _ _ (by rw [shiftLeg_natDegree]; omega)
    have hg0 : Polynomial.derivative^[p] (shiftLeg (p - 1)) = 0 :=
      iterate_derivative_eq_zero_of_natDegree_lt _ _ (by rw [shiftLeg_natDegree]; omega)
    rw [hf1, hg1, hg0, mul_zero, zero_mul, polyInt01_zero, zero_add,
        ite_eq_right (by omega : p ≠ 0), ite_eq_right (by omega : ¬ p ≤ 1)]
    -- Both `f^{(p)}` and `g^{(p-1)}` are positive constants!
    rcases tPoly_shiftLeg_deriv_props p p le_rfl with ⟨hfd, hflc, _, _⟩
    rcases tPoly_shiftLeg_deriv_props (p - 1) (p - 1) le_rfl with ⟨hgd, hglc, _, _⟩
    rw [Nat.sub_self] at hfd hgd
    have hf_const : Polynomial.derivative^[p] (shiftLeg p) = Polynomial.C (tPoly (Polynomial.derivative^[p] (shiftLeg p))).leadingCoeff := by
      apply tPoly_injective; rw [tPoly_C]
      exact Polynomial.eq_C_of_natDegree_eq_zero hfd |>.trans (by rw [Polynomial.leadingCoeff, hfd])
    have hg_const : Polynomial.derivative^[p - 1] (shiftLeg (p - 1)) =
        Polynomial.C (tPoly (Polynomial.derivative^[p - 1] (shiftLeg (p - 1)))).leadingCoeff := by
      apply tPoly_injective; rw [tPoly_C]
      exact Polynomial.eq_C_of_natDegree_eq_zero hgd |>.trans (by rw [Polynomial.leadingCoeff, hgd])
    rw [hf_const, hg_const]
    -- `5 - (2X - 1)^2 = 4 + 4 weightA`, so the integrand is a positive combination of `weightA^p` and `weightA^(p+1)`!
    have h5t : (5 - (2 * Polynomial.X - 1 : Polynomial ℚ) ^ 2) = Polynomial.C 4 + Polynomial.C 4 * weightA := by
      unfold weightA; simp only [map_ofNat]; ring
    have hrew :
        weightA ^ p * Polynomial.C (tPoly (Polynomial.derivative^[p] (shiftLeg p))).leadingCoeff *
          (-(weightA ^ 2 * 0) +
            Polynomial.C (p : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - (2 * Polynomial.X - 1) ^ 2) *
              Polynomial.C (tPoly (Polynomial.derivative^[p - 1] (shiftLeg (p - 1)))).leadingCoeff +
              Polynomial.C 2 * weightA * (2 * Polynomial.X - 1) * 0) +
            Polynomial.C ((3 * p * (p - 1) : ℕ) : ℚ) * weightA *
              Polynomial.C (tPoly (Polynomial.derivative^[p - 1] (shiftLeg (p - 1)))).leadingCoeff) =
        Polynomial.C ((tPoly (Polynomial.derivative^[p] (shiftLeg p))).leadingCoeff *
          (tPoly (Polynomial.derivative^[p - 1] (shiftLeg (p - 1)))).leadingCoeff) *
          (Polynomial.C (2 * (p : ℚ)) * weightA ^ p +
           Polynomial.C (2 * (p : ℚ) + ((3 * p * (p - 1) : ℕ) : ℚ)) * weightA ^ (p + 1)) := by
      rw [h5t, pow_succ weightA p]
      have hhalf4 : Polynomial.C (1 / 2 : ℚ) * Polynomial.C (4 : ℚ) = Polynomial.C 2 := by
        rw [← map_mul]; norm_num
      have hre :
          weightA ^ p * Polynomial.C (tPoly (Polynomial.derivative^[p] (shiftLeg p))).leadingCoeff *
            (-(weightA ^ 2 * 0) +
              Polynomial.C (p : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (Polynomial.C 4 + Polynomial.C 4 * weightA) *
                Polynomial.C (tPoly (Polynomial.derivative^[p - 1] (shiftLeg (p - 1)))).leadingCoeff +
                Polynomial.C 2 * weightA * (2 * Polynomial.X - 1) * 0) +
              Polynomial.C ((3 * p * (p - 1) : ℕ) : ℚ) * weightA *
                Polynomial.C (tPoly (Polynomial.derivative^[p - 1] (shiftLeg (p - 1)))).leadingCoeff) =
          (Polynomial.C (tPoly (Polynomial.derivative^[p] (shiftLeg p))).leadingCoeff *
            Polynomial.C (tPoly (Polynomial.derivative^[p - 1] (shiftLeg (p - 1)))).leadingCoeff) *
            ((Polynomial.C (1 / 2 : ℚ) * Polynomial.C 4) * Polynomial.C (p : ℚ) * weightA ^ p +
             ((Polynomial.C (1 / 2 : ℚ) * Polynomial.C 4) * Polynomial.C (p : ℚ) +
               Polynomial.C ((3 * p * (p - 1) : ℕ) : ℚ)) * (weightA ^ p * weightA)) := by ring
      rw [hre, hhalf4]
      simp only [← map_mul, ← map_add]
    rw [hrew, polyInt01_C_mul, polyInt01_add, polyInt01_C_mul, polyInt01_C_mul]
    have hAp_pos : ∀ m : ℕ, 0 < polyInt01 (weightA ^ m) := fun m => by
      unfold weightA; rw [mul_pow, polyInt01_beta]; positivity
    have h1 := hAp_pos p; have h2 := hAp_pos (p + 1)
    have hcp : (0 : ℚ) < (p : ℚ) := by positivity
    positivity
  · -- Main range `1 ≤ j ≤ p`, i.e., `z < p`, `d = p - 1 - z ≥ 0`!
    generalize hd_def : p - 1 - z = d
    have hp_eq : p = d + z + 1 := by omega
    -- Apply `polyInt01_weightA_proj_E` to both the `R` integral (`i = z + 1, k = d`) and the `S` integral (`i = z, k = d + 1`)!
    let f := shiftLeg p
    let g := shiftLeg (p - 1)
    let fz_t := tPoly (Polynomial.derivative^[z] f)
    let fj_t := tPoly (Polynomial.derivative^[z + 1] f)
    let gz_t := tPoly (Polynomial.derivative^[z] g)
    let F := fz_t.leadingCoeff
    let G := gz_t.leadingCoeff
    rcases tPoly_shiftLeg_deriv_props p z (by omega) with ⟨hfz_deg, hF_pos, hfz_par, _⟩
    rcases tPoly_shiftLeg_deriv_props p (z + 1) (by omega) with ⟨hfj_deg, hFj_pos, _, _⟩
    rcases tPoly_shiftLeg_deriv_props (p - 1) z (by omega) with ⟨hgz_deg, hG_pos, hgz_par, hgz_sub⟩
    rw [show p - z = d + 1 by omega] at hfz_deg hfz_par
    rw [show p - (z + 1) = d by omega] at hfj_deg
    rw [show p - 1 - z = d by omega] at hgz_deg hgz_par hgz_sub
    change fz_t.natDegree = d + 1 at hfz_deg
    change 0 < F at hF_pos
    change fz_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ (d + 1)) * fz_t at hfz_par
    change fj_t.natDegree = d at hfj_deg
    change 0 < fj_t.leadingCoeff at hFj_pos
    change gz_t.natDegree = d at hgz_deg
    change 0 < G at hG_pos
    change gz_t.comp (-Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ d) * gz_t at hgz_par
    change 2 ≤ d → gz_t.coeff (d - 2) = -(((d * (d - 1) : ℕ) : ℚ) / (2 * ((2 * (p - 1) - 1 : ℕ) : ℚ))) * G at hgz_sub
    -- Leading coefficient ratio `fj_t.leadingCoeff = 2 * (d + 1) * F`!
    have hFj_eq : fj_t.leadingCoeff = 2 * ((d + 1 : ℕ) : ℚ) * F := by
      have hd : fj_t = Polynomial.C 2 * Polynomial.derivative fz_t := by
        dsimp only [fj_t, fz_t]; rw [Function.iterate_succ_apply', tPoly_deriv]
      rw [hd, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hlc_d : (Polynomial.derivative fz_t).leadingCoeff = ((d + 1 : ℕ) : ℚ) * F := by
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_derivative, hfz_deg,
            show d + 1 - 1 = d by omega, Polynomial.coeff_derivative]
        have hcf : fz_t.coeff (d + 1) = F := by rw [← hfz_deg]; rfl
        have hcast : ((d : ℕ) : ℚ) + 1 = ((d + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [hcf, hcast]; ring
      rw [hlc_d]; ring
    -- `H_{z+1} / H_z = (p + z + 1) * (d + 1)`!
    let Hz := polyInt01 (weightA ^ z * Polynomial.derivative^[z] f * Polynomial.derivative^[z] f)
    have hHz_pos : 0 < Hz := polyInt01_weightA_shiftLeg_deriv_pos p z (by omega)
    have hHj_eq : polyInt01 (weightA ^ (z + 1) * Polynomial.derivative^[z + 1] f * Polynomial.derivative^[z + 1] f) =
        (((p + z + 1 : ℕ) : ℚ) * ((d + 1 : ℕ) : ℚ)) * Hz := by
      rw [polyInt01_weightA_shiftLeg_deriv_ratio p z]
      congr 1
      have hnat : p * (p + 1) - z * (z + 1) = (p + z + 1) * (d + 1) := by
        have h1 : p * (p + 1) = (p + z + 1) * (d + 1) + z * (z + 1) := by rw [hp_eq]; ring
        omega
      have hle : z * (z + 1) ≤ p * (p + 1) := Nat.mul_le_mul (by omega) (by omega)
      have hq : ((p * (p + 1) : ℕ) : ℚ) - ((z * (z + 1) : ℕ) : ℚ) = ((p * (p + 1) - z * (z + 1) : ℕ) : ℚ) := by
        rw [Nat.cast_sub hle]
      rw [hq, hnat, Nat.cast_mul]
    -- Define `R` and `S` and invoke `neighbor_R_props` and `neighbor_S_props`!
    let t : Polynomial ℚ := 2 * Polynomial.X - 1
    let R : Polynomial ℚ := Polynomial.C (1 / 2 : ℚ) * (1 + t ^ 2) * Polynomial.derivative^[z] g +
      if z = 0 then 0 else Polynomial.C (z : ℚ) * t * Polynomial.derivative^[z - 1] g
    let S : Polynomial ℚ := -(weightA ^ 2 * Polynomial.derivative^[z + 1] g) +
      (if z = 0 then 0 else
        Polynomial.C (z : ℚ) * (Polynomial.C (1 / 2 : ℚ) * (5 - t ^ 2) * Polynomial.derivative^[z - 1] g +
          Polynomial.C 2 * weightA * t * Polynomial.derivative^[z] g)) +
      (if z ≤ 1 then 0 else
        Polynomial.C ((3 * z * (z - 1) : ℕ) : ℚ) * weightA * Polynomial.derivative^[z - 1] g)
    rcases neighbor_R_props p z d hp hp_eq with ⟨hRt_deg, hRt_par, hRd2, hRd0⟩
    rcases neighbor_S_props p z d hp hp_eq with ⟨hSt_deg, hSt_par, hSd3, hSd1⟩
    -- Apply `polyInt01_weightA_proj_E` to both terms!
    have hprojR := polyInt01_weightA_proj_E (z + 1) d R hRt_deg hRt_par
    have hprojS := polyInt01_weightA_proj_E z (d + 1) S hSt_deg hSt_par
    rw [show (z + 1) + d = p by omega] at hprojR
    rw [show z + (d + 1) = p by omega] at hprojS
    dsimp only at hprojR hprojS
    rw [hprojR, hprojS, hHj_eq]
    change 0 < projCoeffE (z + 1) d (tPoly R) / fj_t.leadingCoeff * ((((p + z + 1 : ℕ) : ℚ) * ((d + 1 : ℕ) : ℚ)) * Hz) +
      projCoeffE z (d + 1) (tPoly S) / F * Hz
    rw [hFj_eq]
    -- Now assemble `eq:L8` via `neighbor_L8_alg` and `neighbor_Ddz_pos`!
    have hDdz_pos := neighbor_Ddz_pos d z (by omega)
    have hL8 :
        projCoeffE (z + 1) d (tPoly R) / (2 * ((d + 1 : ℕ) : ℚ) * F) *
          ((((p + z + 1 : ℕ) : ℚ) * ((d + 1 : ℕ) : ℚ)) * Hz) +
        projCoeffE z (d + 1) (tPoly S) / F * Hz =
        (G * Hz / F) *
          (((-24 + 6 * (d : ℚ) + 79 * (d : ℚ) ^ 2 + 62 * (d : ℚ) ^ 3 + 13 * (d : ℚ) ^ 4) +
            (z : ℚ) * (-34 + 187 * (d : ℚ) + 209 * (d : ℚ) ^ 2 + 54 * (d : ℚ) ^ 3) +
            (z : ℚ) ^ 2 * (124 + 221 * (d : ℚ) + 81 * (d : ℚ) ^ 2) +
            (z : ℚ) ^ 3 * (74 + 52 * (d : ℚ)) +
            12 * (z : ℚ) ^ 4) /
          (8 * ((d + 1 : ℕ) : ℚ) * ((2 * p - 3 : ℕ) : ℚ) * ((2 * p + 3 : ℕ) : ℚ))) := by
      unfold projCoeffE
      rw [hRd0, hRd2, hSd1, hSd3, show z + 1 + d = p by omega, show z + (d + 1) = p by omega]
      exact neighbor_L8_alg p d z hp_eq hp F G Hz (ne_of_gt hF_pos)
    rw [hL8]
    have hd1_pos : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := by positivity
    have hp3m_pos : (0 : ℚ) < ((2 * p - 3 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hp3p_pos : (0 : ℚ) < ((2 * p + 3 : ℕ) : ℚ) := by positivity
    positivity

end RSWShuffling


