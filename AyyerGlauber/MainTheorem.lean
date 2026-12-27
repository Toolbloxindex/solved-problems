module

public import AyyerGlauber.Localization
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Basic.Real.Basic

/-!
# Primitivity, Exact Partition Function, Main Theorem, and Low-Length Controls

This module completes the end-to-end formalization of Ayyer's Conjecture 1
(J. Stat. Mech. 2011 P02034, Sec. 6, Eq. 26):

1. Integer stationary equations `M_L w_L = 0` and normalization `∑_η w_L(η) = Z_L`.
2. Primality in `ℤ[α, β]` of every singleton factor `s_i` and pair factor `s_p + s_q`,
   pairwise non-divisibility, and exact non-cancellation across all `L + L*(L-1)/2` factors.
3. Joint primitivity (`gcd_η(w_L(η)) = 1` in `ℤ[α, β]`), exact least-common-denominator
   minimality (`Z_L ∣ D`), and uniqueness of the primitive positive-sum stationary vector.
4. Positivity and closed-form real evaluation of `Z_L` on positive real rates.
5. Headline theorem `AyyerGlauber.theorem_1_ayyer_conjecture_1` for all `L ≥ 1`.
6. Concrete verified low-length controls for `L = 1, 2, 3`.
-/

@[expose] public section

namespace AyyerGlauber

noncomputable section

-- ============================================================================
-- 1. Integer Stationary Vector Identities and Primality of Factors over ℤ
-- ============================================================================

/-- The integer polynomial stationary vector satisfies `M_L w_L = 0` in `RatePoly L`. -/
theorem stationaryWeightsInt_mulVec (L : ℕ) :
    (generatorMatrixPoly L).mulVec (stationaryWeightsInt L) = 0 := by
  funext η
  apply IsFractionRing.injective (RatePoly L) (RateField L)
  rw [Pi.zero_apply, map_zero]
  have hmap :
      algebraMap (RatePoly L) (RateField L)
          ((generatorMatrixPoly L).mulVec (stationaryWeightsInt L) η) =
        (generatorMatrix L).mulVec
          (fun τ => algebraMap (RatePoly L) (RateField L) (stationaryWeightsInt L τ)) η := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl ?_
    intro τ _
    rw [map_mul, generatorMatrix_eq_map, Matrix.map_apply]
  rw [hmap]
  have hscale :
      (generatorMatrix L).mulVec
          (fun τ => algebraMap (RatePoly L) (RateField L) (stationaryWeightsInt L τ)) η =
        algebraMap (RatePoly L) (RateField L) (partitionPoly L) *
          (generatorMatrix L).mulVec (stationaryDist L) η := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro τ _
    rw [algebraMap_stationaryWeightsInt]
    ring
  rw [hscale, stationaryDist_mulVec, Pi.zero_apply, mul_zero]

/-- The integer polynomial stationary weights sum exactly to `Z_L`:
`∑_η w_L(η) = partitionPoly L`. -/
theorem sum_stationaryWeightsInt (L : ℕ) :
    ∑ η : Config L, stationaryWeightsInt L η = partitionPoly L := by
  apply IsFractionRing.injective (RatePoly L) (RateField L)
  rw [map_sum]
  calc
    (∑ η : Config L, algebraMap (RatePoly L) (RateField L) (stationaryWeightsInt L η))
        = ∑ η : Config L, algebraMap (RatePoly L) (RateField L) (partitionPoly L) *
            stationaryDist L η := by
          refine Finset.sum_congr rfl ?_
          intro η _
          exact algebraMap_stationaryWeightsInt L η
    _ = algebraMap (RatePoly L) (RateField L) (partitionPoly L) *
          ∑ η : Config L, stationaryDist L η := by
          rw [← Finset.mul_sum]
    _ = algebraMap (RatePoly L) (RateField L) (partitionPoly L) := by
          rw [stationaryDist_sum, mul_one]

/-- Extended sum rate `s_k` in `RatePoly L` (0 for `k = 0` or `k > L`). -/
def sPolyExt (L : ℕ) (k : ℕ) : RatePoly L :=
  if h : 0 < k ∧ k ≤ L then sPoly L ⟨k - 1, by omega⟩ else 0

/-- Hyperplane linear factor `t_{p,q} = s_p + s_q` in `RatePoly L` for `0 ≤ p < q ≤ L`. -/
def tPolyInt (L : ℕ) (p q : ℕ) : RatePoly L :=
  sPolyExt L p + sPolyExt L q

lemma sPolyExt_zero (L : ℕ) : sPolyExt L 0 = 0 := by
  simp [sPolyExt]

lemma sPolyExt_succ (L : ℕ) (i : Fin L) : sPolyExt L (i.val + 1) = sPoly L i := by
  have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ L := ⟨by omega, by omega⟩
  simp only [sPolyExt, dite_eq_left hi]
  congr 1

lemma tPolyInt_singleton (L : ℕ) (i : Fin L) :
    tPolyInt L 0 (i.val + 1) = sPoly L i := by
  rw [tPolyInt, sPolyExt_zero, zero_add, sPolyExt_succ]

lemma tPolyInt_pair (L : ℕ) (p q : Fin L) :
    tPolyInt L (p.val + 1) (q.val + 1) = sPoly L p + sPoly L q := by
  rw [tPolyInt, sPolyExt_succ, sPolyExt_succ]

lemma prod_tPolyInt_allHyperplanePairs (L : ℕ) :
    ((allHyperplanePairs L).map (fun e => tPolyInt L e.1 e.2)).prod = partitionPoly L := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 0 L ×ˢ Finset.Icc 0 L).filter (fun e : ℕ × ℕ => e.1 < e.2)
  have hlist : ((allHyperplanePairs L).map (fun e => tPolyInt L e.1 e.2)).prod =
      ∏ e ∈ S, tPolyInt L e.1 e.2 := by
    rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, allHyperplanePairs,
      Finset.coe_toList]
  rw [hlist, ← Finset.prod_filter_mul_prod_filter_not S (fun e => e.1 = 0)]
  unfold partitionPoly
  congr 1
  · symm
    refine Finset.prod_nbij (fun i : Fin L => (0, i.val + 1)) ?_ ?_ ?_ ?_
    · intro i _
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, trivial⟩
    · intro a _ b _ h
      have hv : a.val + 1 = b.val + 1 := congrArg Prod.snd h
      exact Fin.ext (by omega)
    · intro e he
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at he
      refine ⟨⟨e.2 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      · exact he.2.symm
      · dsimp; omega
    · intro i _
      exact (tPolyInt_singleton L i).symm
  · symm
    refine Finset.prod_nbij (fun p : Fin L × Fin L => (p.1.val + 1, p.2.val + 1)) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩
    · intro a _ b _ h
      have h1 : a.1.val + 1 = b.1.val + 1 := congrArg Prod.fst h
      have h2 : a.2.val + 1 = b.2.val + 1 := congrArg Prod.snd h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro e he
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at he
      refine ⟨(⟨e.1 - 1, by omega⟩, ⟨e.2 - 1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_coe, pairFinset, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact show e.1 - 1 < e.2 - 1 by omega
      · ext <;> dsimp <;> omega
    · intro p _
      exact (tPolyInt_pair L p.1 p.2).symm

/-- Every singleton factor `s_i = α_i + β_i` is prime in `RatePoly L = ℤ[α, β]`. -/
theorem prime_sPoly (L : ℕ) (i : Fin L) : Prime (sPoly L i) := by
  have heq : sPoly L i = MvPolynomial.X (βIdx i) - (- αPoly L i) := by
    simp [sPoly, βPoly]
    ring
  rw [heq]
  refine prime_X_sub_of_substVar (βIdx i) (- αPoly L i) ?_ ?_
  · rw [map_neg, αPoly, substVar_X, ite_eq_right (αIdx_ne_βIdx i i)]
  · rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, αPoly, MvPolynomial.coeff_X,
      ite_eq_right (by
        intro h
        have hv := congrArg (fun f : Fin (2 * L) →₀ ℕ => f (αIdx i)) h
        simp [(αIdx_ne_βIdx i i).symm] at hv),
      neg_zero]

/-- Every pair factor `s_p + s_q` (`p < q`) is prime in `RatePoly L = ℤ[α, β]`. -/
theorem prime_sPoly_add (L : ℕ) {p q : Fin L} (hpq : p < q) :
    Prime (sPoly L p + sPoly L q) := by
  have hne : p ≠ q := ne_of_lt hpq
  have h1 : αIdx p ≠ βIdx q := αIdx_ne_βIdx p q
  have h2 : βIdx p ≠ βIdx q := fun h => hne (βIdx_injective L h)
  have h3 : αIdx q ≠ βIdx q := αIdx_ne_βIdx q q
  let c : RatePoly L := -(αPoly L p + βPoly L p + αPoly L q)
  have heq : sPoly L p + sPoly L q = MvPolynomial.X (βIdx q) - c := by
    simp only [c, sPoly, βPoly]
    ring
  rw [heq]
  refine prime_X_sub_of_substVar (βIdx q) c ?_ ?_
  · simp only [c, map_neg, map_add, αPoly, βPoly, substVar_X, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  · have hcoeff_X : ∀ v : Fin (2 * L), v ≠ βIdx q →
        (MvPolynomial.X v : RatePoly L).coeff (Finsupp.single (βIdx q) 1) = 0 := by
      intro v hv
      rw [MvPolynomial.coeff_X, ite_eq_right]
      intro h
      have hval := congrArg (fun f : Fin (2 * L) →₀ ℕ => f v) h
      simp [hv.symm] at hval
    simp only [c, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, αPoly, βPoly, hcoeff_X _ h1, hcoeff_X _ h2, hcoeff_X _ h3,
      add_zero, neg_zero]

/-- Every factor `t_{p,q}` (`0 ≤ p < q ≤ L`) of `partitionPoly L` is prime in `RatePoly L`. -/
theorem prime_tPolyInt (L : ℕ) {p q : ℕ} (hpq : p < q) (hq : q ≤ L) :
    Prime (tPolyInt L p q) := by
  by_cases hp0 : p = 0
  · subst hp0
    let k : Fin L := ⟨q - 1, by omega⟩
    have hqeq : q = k.val + 1 := by dsimp [k]; omega
    rw [hqeq, tPolyInt_singleton]
    exact prime_sPoly L k
  · let pf : Fin L := ⟨p - 1, by omega⟩
    let qf : Fin L := ⟨q - 1, by omega⟩
    have hpeq : p = pf.val + 1 := by dsimp [pf]; omega
    have hqeq : q = qf.val + 1 := by dsimp [qf]; omega
    rw [hpeq, hqeq, tPolyInt_pair]
    exact prime_sPoly_add L (show pf < qf by dsimp [pf, qf]; exact show p - 1 < q - 1 by omega)

lemma αβToSD_map_tPolyInt (L : ℕ) (p q : ℕ) :
    αβToSD L (MvPolynomial.map (Int.castRingHom ℚ) (tPolyInt L p q)) = tPolyQ L p q := by
  have hs : ∀ k : ℕ,
      αβToSD L (MvPolynomial.map (Int.castRingHom ℚ) (sPolyExt L k)) = sQPolyExt L k := by
    intro k
    unfold sPolyExt sQPolyExt
    by_cases hk : 0 < k ∧ k ≤ L
    · rw [dite_eq_left hk, dite_eq_left hk]
      have h1 : MvPolynomial.map (Int.castRingHom ℚ) (sPoly L ⟨k - 1, by omega⟩) =
          sdToαβ L (MvPolynomial.X (αIdx ⟨k - 1, by omega⟩)) := by
        rw [sdToαβ_X_α, sPoly, αPoly, βPoly, map_add, MvPolynomial.map_X, MvPolynomial.map_X]
      rw [h1, αβToSD_sdToαβ]
    · rw [dite_eq_right hk, dite_eq_right hk, map_zero, map_zero]
  rw [tPolyInt, tPolyQ, map_add, map_add, hs p, hs q]

/-- Distinct hyperplane factors `t_{p,q}` do not divide each other in `RatePoly L`. -/
lemma not_dvd_tPolyInt_of_ne (L : ℕ) {e₁ e₂ : ℕ × ℕ}
    (h1 : e₁ ∈ allHyperplanePairs L) (h2 : e₂ ∈ allHyperplanePairs L) (hne : e₁ ≠ e₂) :
    ¬ tPolyInt L e₁.1 e₁.2 ∣ tPolyInt L e₂.1 e₂.2 := by
  rintro ⟨Q, hQ⟩
  have hc1 := (mem_allHyperplanePairs L e₁).mp h1
  have hc2 := (mem_allHyperplanePairs L e₂).mp h2
  have hQ_sd : tPolyQ L e₁.1 e₁.2 ∣ tPolyQ L e₂.1 e₂.2 := by
    refine ⟨αβToSD L (MvPolynomial.map (Int.castRingHom ℚ) Q), ?_⟩
    have h := congrArg (fun P => αβToSD L (MvPolynomial.map (Int.castRingHom ℚ) P)) hQ
    simpa [map_mul, αβToSD_map_tPolyInt] using h
  have hpi0 := (piHyp_eq_zero_iff_dvd L e₁.1 e₁.2 hc1.1 hc1.2 _).mpr hQ_sd
  exact piHyp_tPolyQ_ne_zero L e₁.1 e₁.2 hc1.1 hc1.2 hc2.1 hc2.2 hne.symm hpi0

/-- `partitionPoly L` is primitive (content 1 in `ℤ[α, β]`). -/
theorem isPrimitive_partitionPoly (L : ℕ) : IsPrimitive (partitionPoly L) := by
  rw [← prod_tPolyInt_allHyperplanePairs L]
  have hmem : ∀ e ∈ allHyperplanePairs L, IsPrimitive (tPolyInt L e.1 e.2) := by
    intro e he
    have hc := (mem_allHyperplanePairs L e).mp he
    by_cases hp0 : e.1 = 0
    · let k : Fin L := ⟨e.2 - 1, by omega⟩
      have heq : tPolyInt L e.1 e.2 = sSumPoly L {k} := by
        rw [hp0, show e.2 = k.val + 1 by dsimp [k]; omega, tPolyInt_singleton]
        simp [sSumPoly]
      rw [heq]
      exact isPrimitive_sSumPoly L (Finset.singleton_nonempty k)
    · let pf : Fin L := ⟨e.1 - 1, by omega⟩
      let qf : Fin L := ⟨e.2 - 1, by omega⟩
      have hne : pf ≠ qf := by
        intro h; have := congrArg Fin.val h; dsimp [pf, qf] at this; omega
      have heq : tPolyInt L e.1 e.2 = sSumPoly L {pf, qf} := by
        rw [show e.1 = pf.val + 1 by dsimp [pf]; omega,
          show e.2 = qf.val + 1 by dsimp [qf]; omega, tPolyInt_pair]
        simp [sSumPoly, hne]
      rw [heq]
      exact isPrimitive_sSumPoly L (by simp)
  have hprod_prim : ∀ (l : List (ℕ × ℕ)),
      (∀ e ∈ l, IsPrimitive (tPolyInt L e.1 e.2)) →
        IsPrimitive ((l.map (fun e => tPolyInt L e.1 e.2)).prod) := by
    intro l
    induction l with
    | nil => intro _; exact isPrimitive_one
    | cons a rest ih =>
      intro h
      simp only [List.map_cons, List.prod_cons]
      exact (h a List.mem_cons_self).mul (ih (fun e he => h e (List.mem_cons_of_mem a he)))
  exact hprod_prim (allHyperplanePairs L) hmem

lemma partitionPoly_ne_zero (L : ℕ) : partitionPoly L ≠ 0 :=
  (isPrimitive_partitionPoly L).ne_zero

-- ============================================================================
-- 2. Non-Cancellation, Joint Primitivity, and Exact LCD Minimality
-- ============================================================================

/-- No singleton factor `s_k` divides all integer stationary weights `w_L(η)`. -/
theorem not_forall_dvd_stationaryWeightsInt_singleton (L : ℕ) (k : Fin L) :
    ¬ ∀ η : Config L, sPoly L k ∣ stationaryWeightsInt L η := by
  intro hall
  have hdvd_spin : sPoly L k ∣ scaledSpinMomentInt L {k} := by
    unfold scaledSpinMomentInt spinMoment
    refine Finset.dvd_sum ?_
    intro η _
    exact dvd_mul_of_dvd_right (hall η) _
  obtain ⟨R, hR⟩ := hdvd_spin
  apply not_dvd_partitionPoly_mul_omega_singleton L k
  refine ⟨R, ?_⟩
  rw [← stationarySpinMoment_singleton L k, ← algebraMap_scaledSpinMomentInt L {k}, hR]

/-- No pair factor `s_p + s_q` (`p < q`) divides all integer stationary weights `w_L(η)`. -/
theorem not_forall_dvd_stationaryWeightsInt_pair (L : ℕ) {p q : Fin L} (hpq : p < q) :
    ¬ ∀ η : Config L, (sPoly L p + sPoly L q) ∣ stationaryWeightsInt L η := by
  intro hall
  have hdvd_spin : (sPoly L p + sPoly L q) ∣ scaledSpinMomentInt L {p, q} := by
    unfold scaledSpinMomentInt spinMoment
    refine Finset.dvd_sum ?_
    intro η _
    exact dvd_mul_of_dvd_right (hall η) _
  obtain ⟨R, hR⟩ := hdvd_spin
  apply not_dvd_partitionPoly_mul_omega_pair L hpq
  refine ⟨R, ?_⟩
  rw [← stationarySpinMoment_pair L hpq, ← algebraMap_scaledSpinMomentInt L {p, q}, hR]

lemma not_forall_dvd_stationaryWeightsInt_tPolyInt (L : ℕ) {e : ℕ × ℕ}
    (he : e ∈ allHyperplanePairs L) :
    ¬ ∀ η : Config L, tPolyInt L e.1 e.2 ∣ stationaryWeightsInt L η := by
  have hc := (mem_allHyperplanePairs L e).mp he
  by_cases hp0 : e.1 = 0
  · let k : Fin L := ⟨e.2 - 1, by omega⟩
    have heq : tPolyInt L e.1 e.2 = sPoly L k := by
      rw [hp0, show e.2 = k.val + 1 by dsimp [k]; omega, tPolyInt_singleton]
    rw [heq]
    exact not_forall_dvd_stationaryWeightsInt_singleton L k
  · let pf : Fin L := ⟨e.1 - 1, by omega⟩
    let qf : Fin L := ⟨e.2 - 1, by omega⟩
    have heq : tPolyInt L e.1 e.2 = sPoly L pf + sPoly L qf := by
      rw [show e.1 = pf.val + 1 by dsimp [pf]; omega,
        show e.2 = qf.val + 1 by dsimp [qf]; omega, tPolyInt_pair]
    rw [heq]
    exact not_forall_dvd_stationaryWeightsInt_pair L
      (show pf < qf by dsimp [pf, qf]; exact show e.1 - 1 < e.2 - 1 by omega)

/-- General domain helper: any divisor of a product of primes divisible by none of those primes
must be a unit. -/
lemma isUnit_of_dvd_prod_primes {R : Type*} [CommRing R] [IsDomain R]
    (fs : List R) (hprime : ∀ f ∈ fs, Prime f) (d : R)
    (hdvd : d ∣ fs.prod) (hnot : ∀ f ∈ fs, ¬ f ∣ d) : IsUnit d := by
  induction fs with
  | nil =>
    simp only [List.prod_nil] at hdvd
    exact isUnit_of_dvd_one hdvd
  | cons f rest ih =>
    simp only [List.prod_cons] at hdvd
    have hf : Prime f := hprime f List.mem_cons_self
    have hnf : ¬ f ∣ d := hnot f List.mem_cons_self
    obtain ⟨q, hq⟩ := hdvd
    have hfq : f ∣ q := by
      have hf_dq : f ∣ d * q := ⟨rest.prod, hq.symm⟩
      exact (hf.dvd_or_dvd hf_dq).resolve_left hnf
    obtain ⟨q', rfl⟩ := hfq
    have hd_rest : d ∣ rest.prod := by
      refine ⟨q', ?_⟩
      apply mul_left_cancel₀ hf.ne_zero
      linear_combination hq
    exact ih (fun g hg => hprime g (List.mem_cons_of_mem f hg)) hd_rest
      (fun g hg => hnot g (List.mem_cons_of_mem f hg))

/-- Joint primitivity of the integer stationary weights `w_L(η)` in `ℤ[α, β]`:
`gcd_η(w_L(η)) = 1`. -/
theorem stationaryWeightsInt_primitive (L : ℕ) (d : RatePoly L)
    (hd : ∀ η : Config L, d ∣ stationaryWeightsInt L η) : IsUnit d := by
  let fs : List (RatePoly L) := (allHyperplanePairs L).map (fun e => tPolyInt L e.1 e.2)
  have hprod : fs.prod = partitionPoly L := prod_tPolyInt_allHyperplanePairs L
  have hd_Z : d ∣ fs.prod := by
    rw [hprod, ← sum_stationaryWeightsInt L]
    exact Finset.dvd_sum (fun η _ => hd η)
  have hprime : ∀ f ∈ fs, Prime f := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have hc := (mem_allHyperplanePairs L e).mp he
    exact prime_tPolyInt L hc.1 hc.2
  have hnot : ∀ f ∈ fs, ¬ f ∣ d := by
    intro f hf hfd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    exact not_forall_dvd_stationaryWeightsInt_tPolyInt L he (fun η => dvd_trans hfd (hd η))
  exact isUnit_of_dvd_prod_primes fs hprime d hd_Z hnot

/-- Exact least-common-denominator property: any `D ∈ ℤ[α, β]` clearing all denominators of
the rational stationary distribution `v_L` is divisible by `partitionPoly L`. -/
theorem partitionPoly_dvd_of_clears (L : ℕ) (D : RatePoly L)
    (hclears : ∀ η : Config L, ∃ N : RatePoly L,
      algebraMap (RatePoly L) (RateField L) D * stationaryDist L η =
        algebraMap (RatePoly L) (RateField L) N) :
    partitionPoly L ∣ D := by
  choose N hN using hclears
  have hcross : ∀ η : Config L, D * stationaryWeightsInt L η = partitionPoly L * N η := by
    intro η
    apply IsFractionRing.injective (RatePoly L) (RateField L)
    rw [map_mul, map_mul, algebraMap_stationaryWeightsInt, ← hN η]
    ring
  let fs : List (RatePoly L) := (allHyperplanePairs L).map (fun e => tPolyInt L e.1 e.2)
  have hprod : fs.prod = partitionPoly L := prod_tPolyInt_allHyperplanePairs L
  have hprime : ∀ f ∈ fs, Prime f := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have hc := (mem_allHyperplanePairs L e).mp he
    exact prime_tPolyInt L hc.1 hc.2
  have hcoprime : fs.Pairwise (fun f g => ¬ f ∣ g) := by
    rw [List.pairwise_map]
    exact (nodup_allHyperplanePairs L).imp_of_mem
      (fun {e₁ e₂} h1 h2 hne => not_dvd_tPolyInt_of_ne L h1 h2 hne)
  have hdvd_each : ∀ f ∈ fs, f ^ 1 ∣ D := by
    intro f hf
    rw [pow_one]
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have hc := (mem_allHyperplanePairs L e).mp he
    have hf_prime : Prime (tPolyInt L e.1 e.2) := prime_tPolyInt L hc.1 hc.2
    have hnot_all := not_forall_dvd_stationaryWeightsInt_tPolyInt L he
    have hex : ∃ η : Config L, ¬ tPolyInt L e.1 e.2 ∣ stationaryWeightsInt L η := by
      by_contra h
      push Not at h
      exact hnot_all h
    obtain ⟨η₀, hη₀⟩ := hex
    have hf_Z : tPolyInt L e.1 e.2 ∣ partitionPoly L := by
      rw [← hprod]
      exact List.dvd_prod hf
    have hf_prod : tPolyInt L e.1 e.2 ∣ D * stationaryWeightsInt L η₀ := by
      rw [hcross η₀]
      exact dvd_mul_of_dvd_left hf_Z (N η₀)
    exact (hf_prime.dvd_or_dvd hf_prod).resolve_right hη₀
  have hpow := prod_dvd_of_prime_list fs hprime hcoprime 1 D hdvd_each
  have hmap1 : (fs.map (· ^ 1)).prod = fs.prod := by
    simp
  rwa [hmap1, hprod] at hpow

-- ============================================================================
-- 3. Real Evaluation, Positivity, and Uniqueness up to Sign
-- ============================================================================

/-- Pack real rate vectors `(α, β)` into a `Fin (2 * L) → ℝ` assignment. -/
def combineRates {L : ℕ} (α β : Fin L → ℝ) : Fin (2 * L) → ℝ :=
  fun k => if h : k.val < L then α ⟨k.val, h⟩ else β ⟨k.val - L, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.two_mul L ▸ k.isLt)⟩

/-- Evaluate an integer rate polynomial `P ∈ ℤ[α, β]` at real rates `(α, β)`. -/
def evalReal (L : ℕ) (α β : Fin L → ℝ) : RatePoly L →+* ℝ :=
  (MvPolynomial.eval (combineRates α β)).comp (MvPolynomial.map (Int.castRingHom ℝ))

lemma evalReal_αPoly (L : ℕ) (α β : Fin L → ℝ) (i : Fin L) :
    evalReal L α β (αPoly L i) = α i := by
  simp [evalReal, αPoly, combineRates, αIdx, i.isLt]

lemma evalReal_βPoly (L : ℕ) (α β : Fin L → ℝ) (i : Fin L) :
    evalReal L α β (βPoly L i) = β i := by
  have hlt : ¬ (L + i.val < L) := by omega
  simp [evalReal, βPoly, combineRates, βIdx, hlt]

lemma evalReal_sPoly (L : ℕ) (α β : Fin L → ℝ) (i : Fin L) :
    evalReal L α β (sPoly L i) = α i + β i := by
  rw [sPoly, map_add, evalReal_αPoly, evalReal_βPoly]

/-- Closed-form real evaluation of `Z_L` on arbitrary real rates `(α, β)`. -/
theorem evalReal_partitionPoly (L : ℕ) (α β : Fin L → ℝ) :
    evalReal L α β (partitionPoly L) =
      (∏ i : Fin L, (α i + β i)) *
        ∏ p ∈ pairFinset L, (α p.1 + β p.1 + α p.2 + β p.2) := by
  unfold partitionPoly
  rw [map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro i _
    exact evalReal_sPoly L α β i
  · refine Finset.prod_congr rfl ?_
    intro p _
    rw [map_add, evalReal_sPoly, evalReal_sPoly]
    ring

/-- Strict positivity of `Z_L` whenever all transition rates `α_i, β_i` are strictly positive. -/
theorem evalReal_partitionPoly_pos (L : ℕ) (α β : Fin L → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    0 < evalReal L α β (partitionPoly L) := by
  rw [evalReal_partitionPoly]
  refine mul_pos ?_ ?_
  · exact Finset.prod_pos (fun i _ => add_pos (hα i) (hβ i))
  · exact Finset.prod_pos (fun p _ => by linarith [hα p.1, hβ p.1, hα p.2, hβ p.2])

/-- Units of `MvPolynomial σ ℤ` are precisely `±1`. -/
lemma isUnit_mvPolynomial_int_iff {σ : Type*} (u : MvPolynomial σ ℤ) :
    IsUnit u ↔ u = 1 ∨ u = -1 := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases Int.isUnit_iff.mp hr with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨1, isUnit_one, by simp⟩
    · exact ⟨-1, isUnit_one.neg, by simp⟩

/-- Uniqueness of the primitive positive-sum integer stationary vector `w_L` and exact
normalization factor `Z_L`. -/
theorem stationaryWeightsInt_unique_of_primitive (L : ℕ) (w : Config L → RatePoly L)
    (hstat : (generatorMatrixPoly L).mulVec w = 0)
    (hprim : ∀ d : RatePoly L, (∀ η : Config L, d ∣ w η) → IsUnit d)
    (hpos : 0 < evalReal L (fun _ => 1) (fun _ => 1) (∑ η : Config L, w η)) :
    w = stationaryWeightsInt L ∧ ∑ η : Config L, w η = partitionPoly L := by
  let Z : RatePoly L := ∑ η : Config L, w η
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have h := hpos
    change 0 < evalReal L (fun _ => 1) (fun _ => 1) Z at h
    rw [h0, map_zero] at h
    exact lt_irrefl 0 h
  have hZf_ne : algebraMap (RatePoly L) (RateField L) Z ≠ 0 := fun h =>
    hZ_ne ((IsFractionRing.injective (RatePoly L) (RateField L)) (by simpa using h))
  let v : Config L → RateField L :=
    fun η => algebraMap (RatePoly L) (RateField L) (w η) /
      algebraMap (RatePoly L) (RateField L) Z
  have hv_stat : (generatorMatrix L).mulVec v = 0 := by
    funext η
    rw [Pi.zero_apply]
    apply mul_left_cancel₀ hZf_ne
    rw [mul_zero]
    have hmul :
        algebraMap (RatePoly L) (RateField L) Z * (generatorMatrix L).mulVec v η =
          algebraMap (RatePoly L) (RateField L) ((generatorMatrixPoly L).mulVec w η) := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
      conv_rhs => rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro τ _
      rw [map_mul, generatorMatrix_eq_map, Matrix.map_apply]
      dsimp only [v]
      field_simp [hZf_ne]
    rw [hmul, hstat, Pi.zero_apply, map_zero]
  have hv_sum : ∑ η : Config L, v η = 1 := by
    dsimp only [v]
    rw [← Finset.sum_div, ← map_sum (algebraMap (RatePoly L) (RateField L))]
    exact div_self hZf_ne
  have hv_eq : v = stationaryDist L := stationaryDist_unique L v hv_stat hv_sum
  have hclears : ∀ η : Config L,
      algebraMap (RatePoly L) (RateField L) Z * stationaryDist L η =
        algebraMap (RatePoly L) (RateField L) (w η) := by
    intro η
    rw [← hv_eq]
    dsimp only [v]
    exact mul_div_cancel₀ _ hZf_ne
  have hZdvd : partitionPoly L ∣ Z :=
    partitionPoly_dvd_of_clears L Z (fun η => ⟨w η, hclears η⟩)
  obtain ⟨c, hc⟩ := hZdvd
  have hw_eq : ∀ η : Config L, w η = c * stationaryWeightsInt L η := by
    intro η
    apply IsFractionRing.injective (RatePoly L) (RateField L)
    rw [← hclears η, hc, map_mul, map_mul, algebraMap_stationaryWeightsInt]
    ring
  have hc_unit : IsUnit c := hprim c (fun η => ⟨stationaryWeightsInt L η, hw_eq η⟩)
  have hc_one : c = 1 := by
    rcases (isUnit_mvPolynomial_int_iff c).mp hc_unit with rfl | rfl
    · rfl
    · exfalso
      have hZpos : 0 < evalReal L (fun _ => 1) (fun _ => 1) (partitionPoly L) :=
        evalReal_partitionPoly_pos L (fun _ => 1) (fun _ => 1)
          (fun _ => zero_lt_one) (fun _ => zero_lt_one)
      have hneg : evalReal L (fun _ => 1) (fun _ => 1) Z =
          - evalReal L (fun _ => 1) (fun _ => 1) (partitionPoly L) := by
        rw [hc, map_mul, map_neg, map_one, mul_neg_one]
      have h1 : 0 < evalReal L (fun _ => 1) (fun _ => 1) Z := hpos
      linarith
  refine ⟨funext (fun η => by rw [hw_eq η, hc_one, one_mul]), ?_⟩
  change Z = partitionPoly L
  rw [hc, hc_one, mul_one]

-- ============================================================================
-- 4. Headline Theorem: Full Settlement of Ayyer's Conjecture 1 (Eq. 26)
-- ============================================================================

/-- **Theorem 1 (Ayyer's Conjecture 1, J. Stat. Mech. 2011 P02034, Sec. 6, Eq. 26).**

For every chain length `L ≥ 1`, the stationary distribution `v_L` of the 1D disordered
asymmetric Glauber chain on `Fin L → Bool` possesses an exact, globally primitive integer
polynomial stationary weight vector `w_L(η) = Z_L * v_L(η) ∈ ℤ[α_1, ..., α_L, β_1, ..., β_L]`
whose exact normalization factor (and unique least common denominator up to sign) is:

  `Z_L(α, β) = ∏_{i=1}^L (α_i + β_i) ∏_{1 ≤ i < j ≤ L} (α_i + β_i + α_j + β_j)`.
-/
theorem theorem_1_ayyer_conjecture_1 (L : ℕ) (_hL : 1 ≤ L) :
    (generatorMatrixPoly L).mulVec (stationaryWeightsInt L) = 0 ∧
    (∑ η : Config L, stationaryWeightsInt L η = partitionPoly L) ∧
    (∀ η : Config L,
      algebraMap (RatePoly L) (RateField L) (stationaryWeightsInt L η) =
        algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationaryDist L η) ∧
    (∀ d : RatePoly L, (∀ η : Config L, d ∣ stationaryWeightsInt L η) → IsUnit d) ∧
    (∀ D : RatePoly L,
      (∀ η : Config L, ∃ N : RatePoly L,
        algebraMap (RatePoly L) (RateField L) D * stationaryDist L η =
          algebraMap (RatePoly L) (RateField L) N) →
      partitionPoly L ∣ D) ∧
    (∀ w : Config L → RatePoly L,
      (generatorMatrixPoly L).mulVec w = 0 →
      (∀ d : RatePoly L, (∀ η : Config L, d ∣ w η) → IsUnit d) →
      (0 < evalReal L (fun _ => 1) (fun _ => 1) (∑ η : Config L, w η)) →
      w = stationaryWeightsInt L ∧ ∑ η : Config L, w η = partitionPoly L) ∧
    (∀ α β : Fin L → ℝ, (∀ i, 0 < α i) → (∀ i, 0 < β i) →
      evalReal L α β (partitionPoly L) =
        (∏ i : Fin L, (α i + β i)) *
          ∏ p ∈ pairFinset L, (α p.1 + β p.1 + α p.2 + β p.2) ∧
      0 < evalReal L α β (partitionPoly L)) :=
  ⟨stationaryWeightsInt_mulVec L,
   sum_stationaryWeightsInt L,
   algebraMap_stationaryWeightsInt L,
   stationaryWeightsInt_primitive L,
   partitionPoly_dvd_of_clears L,
   stationaryWeightsInt_unique_of_primitive L,
   fun α β hα hβ => ⟨evalReal_partitionPoly L α β, evalReal_partitionPoly_pos L α β hα hβ⟩⟩

-- ============================================================================
-- 5. Concrete Verified Low-Length Controls (L = 1, 2, 3)
-- ============================================================================

/-- Helper to identify `stationaryWeightsInt L` by verifying `M_L w = 0` and `∑ w = Z_L`. -/
lemma stationaryWeightsInt_eq_of_mulVec_of_sum (L : ℕ) (w : Config L → RatePoly L)
    (hstat : (generatorMatrixPoly L).mulVec w = 0)
    (hsum : ∑ η : Config L, w η = partitionPoly L) :
    stationaryWeightsInt L = w := by
  have hZf_ne : algebraMap (RatePoly L) (RateField L) (partitionPoly L) ≠ 0 := fun h =>
    partitionPoly_ne_zero L
      ((IsFractionRing.injective (RatePoly L) (RateField L)) (by simpa using h))
  let v : Config L → RateField L :=
    fun η => algebraMap (RatePoly L) (RateField L) (w η) /
      algebraMap (RatePoly L) (RateField L) (partitionPoly L)
  have hv_stat : (generatorMatrix L).mulVec v = 0 := by
    funext η
    rw [Pi.zero_apply]
    apply mul_left_cancel₀ hZf_ne
    rw [mul_zero]
    have hmul :
        algebraMap (RatePoly L) (RateField L) (partitionPoly L) *
            (generatorMatrix L).mulVec v η =
          algebraMap (RatePoly L) (RateField L) ((generatorMatrixPoly L).mulVec w η) := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
      conv_rhs => rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro τ _
      rw [map_mul, generatorMatrix_eq_map, Matrix.map_apply]
      dsimp only [v]
      field_simp [hZf_ne]
    rw [hmul, hstat, Pi.zero_apply, map_zero]
  have hv_sum : ∑ η : Config L, v η = 1 := by
    dsimp only [v]
    rw [← Finset.sum_div, ← map_sum, hsum]
    exact div_self hZf_ne
  have hv_eq : v = stationaryDist L := stationaryDist_unique L v hv_stat hv_sum
  funext η
  apply IsFractionRing.injective (RatePoly L) (RateField L)
  rw [algebraMap_stationaryWeightsInt, ← hv_eq]
  dsimp only [v]
  exact mul_div_cancel₀ _ hZf_ne

/-- Control `L = 1`: exact normalization factor `Z_1 = α_0 + β_0`. -/
theorem partitionPoly_one :
    partitionPoly 1 = αPoly 1 0 + βPoly 1 0 := by
  unfold partitionPoly
  have hp : pairFinset 1 = ∅ := by
    ext ⟨a, b⟩
    fin_cases a; fin_cases b
    simp [pairFinset]
  rw [hp, Finset.prod_empty, mul_one, Fin.prod_univ_one, sPoly]

/-- Explicit stationary weights for `L = 1`. -/
def weightsOne (η : Config 1) : RatePoly 1 :=
  if η 0 then βPoly 1 0 else αPoly 1 0

/-- Control `L = 1`: exact stationary weights `w_1(0) = α_0`, `w_1(1) = β_0`. -/
theorem stationaryWeightsInt_one :
    stationaryWeightsInt 1 = weightsOne := by
  apply stationaryWeightsInt_eq_of_mulVec_of_sum 1 weightsOne
  · funext η
    rw [Pi.zero_apply, generatorMatrixPoly, generatorMatrixR_mulVec, Fin.sum_univ_one]
    have hleft_eta : leftSpin η 0 = false := by simp [leftSpin]
    have hleft_flip : leftSpin (flipSite η 0) 0 = false := by simp [leftSpin]
    cases h0 : η 0 <;>
      simp [weightsOne, flipRatePoly, flipSite_self, hleft_eta, hleft_flip, h0] <;> ring
  · have hsum : (∑ η : Config 1, weightsOne η) =
        weightsOne (fun _ => false) + weightsOne (fun _ => true) := by
      have heq : (Finset.univ : Finset (Config 1)) = {fun _ => false, fun _ => true} := by
        ext η
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases h0 : η 0
        · left; funext i; fin_cases i; exact h0
        · right; funext i; fin_cases i; exact h0
      have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
        intro h; have := congrFun h 0; simp at this
      rw [heq, Finset.sum_pair hne]
    rw [hsum, partitionPoly_one]
    simp [weightsOne]

/-- Control `L = 2`: exact normalization factor `Z_2 = s_0 s_1 (s_0 + s_1)`. -/
theorem partitionPoly_two :
    partitionPoly 2 = sPoly 2 0 * sPoly 2 1 * (sPoly 2 0 + sPoly 2 1) := by
  unfold partitionPoly
  have hp : pairFinset 2 = {(0, 1)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [pairFinset]
  rw [hp, Finset.prod_singleton, Fin.prod_univ_two]

/-- Explicit stationary weights for `L = 2`. -/
def weightsTwo (η : Config 2) : RatePoly 2 :=
  let a0 := αPoly 2 0
  let b0 := βPoly 2 0
  let a1 := αPoly 2 1
  let b1 := βPoly 2 1
  match η 0, η 1 with
  | false, false => a0 * (a0 * a1 + b0 * b1 + a1 * (a1 + b1))
  | false, true  => a0 * (a0 * b1 + b0 * a1 + b1 * (a1 + b1))
  | true,  false => b0 * (a0 * a1 + b0 * b1 + b1 * (a1 + b1))
  | true,  true  => b0 * (a0 * b1 + b0 * a1 + a1 * (a1 + b1))

/-- Control `L = 2`: exact identification of all 4 integer stationary weights `w_2(η)`. -/
theorem stationaryWeightsInt_two :
    stationaryWeightsInt 2 = weightsTwo := by
  apply stationaryWeightsInt_eq_of_mulVec_of_sum 2 weightsTwo
  · funext η
    rw [Pi.zero_apply, generatorMatrixPoly, generatorMatrixR_mulVec, Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hls0 : ∀ τ : Config 2, leftSpin τ 0 = false := fun _ => by simp [leftSpin]
    have hls1 : ∀ τ : Config 2, leftSpin τ 1 = τ 0 := fun _ => by simp [leftSpin]
    cases h0 : η 0 <;> cases h1 : η 1 <;>
      simp [weightsTwo, flipRatePoly, hls0, hls1, flipSite_self,
        flipSite_of_ne η h01, flipSite_of_ne η h10, h0, h1] <;> ring
  · have hbij : (∑ η : Config 2, weightsTwo η) =
        ∑ b0 : Bool, ∑ b1 : Bool, weightsTwo (fun i => if i = 0 then b0 else b1) := by
      let e : Config 2 ≃ Bool × Bool :=
        ⟨fun η => (η 0, η 1),
         fun p i => if i = 0 then p.1 else p.2,
         fun η => by funext i; fin_cases i <;> rfl,
         fun ⟨b0, b1⟩ => by simp⟩
      rw [Fintype.sum_equiv e _ (fun p => weightsTwo (e.symm p)) (fun η => by simp)]
      rw [Fintype.sum_prod_type]
      rfl
    rw [hbij, partitionPoly_two]
    simp [weightsTwo, sPoly]
    ring

/-- Control `L = 3`: exact normalization factor
`Z_3 = s_0 s_1 s_2 (s_0 + s_1) (s_0 + s_2) (s_1 + s_2)`. -/
theorem partitionPoly_three :
    partitionPoly 3 =
      sPoly 3 0 * sPoly 3 1 * sPoly 3 2 *
        (sPoly 3 0 + sPoly 3 1) * (sPoly 3 0 + sPoly 3 2) * (sPoly 3 1 + sPoly 3 2) := by
  unfold partitionPoly
  have hp : pairFinset 3 = {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [pairFinset]
  rw [hp, Fin.prod_univ_three]
  have h1 : ((0 : Fin 3), (1 : Fin 3)) ∉ ({((0 : Fin 3), (2 : Fin 3)), (1, 2)} :
      Finset (Fin 3 × Fin 3)) := by decide
  have h2 : ((0 : Fin 3), (2 : Fin 3)) ∉ ({((1 : Fin 3), (2 : Fin 3))} :
      Finset (Fin 3 × Fin 3)) := by decide
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]
  ring

/-- Explicit closed-form scaled spin moments `Z_3 * W(S) ∈ ℤ[α, β]` for all 8 subsets `S ⊆ Fin 3`,
showing exact cancellation of the 3-site subset sum `s_0 + s_1 + s_2`. -/
def scaledSpinThree (S : Finset (Fin 3)) : RatePoly 3 :=
  let s0 := sPoly 3 0
  let s1 := sPoly 3 1
  let s2 := sPoly 3 2
  let d0 := dPoly 3 0
  let d1 := dPoly 3 1
  let d2 := dPoly 3 2
  match decide (0 ∈ S), decide (1 ∈ S), decide (2 ∈ S) with
  | false, false, false => s0 * s1 * s2 * (s0 + s1) * (s0 + s2) * (s1 + s2)
  | true,  false, false => d0 * s1 * s2 * (s0 + s1) * (s0 + s2) * (s1 + s2)
  | false, true,  false => d0 * d1 * s2 * (s0 + s1) * (s0 + s2) * (s1 + s2)
  | false, false, true  => d0 * d1 * d2 * (s0 + s1) * (s0 + s2) * (s1 + s2)
  | true,  true,  false => d1 * (d0 ^ 2 + s0 * s1) * s2 * (s0 + s2) * (s1 + s2)
  | true,  false, true  => d1 * d2 * (d0 ^ 2 * (s0 + s1) + (d0 ^ 2 + s0 * s1) * s2) * (s1 + s2)
  | false, true,  true  =>
      d1 ^ 2 * d2 * (d0 ^ 2 * (s0 + s1) + (d0 ^ 2 + s0 * s1) * s2) +
        d2 * s0 * s1 * s2 * (s0 + s1) * (s0 + s2)
  | true,  true,  true  =>
      d0 * d1 ^ 2 * d2 * (d0 ^ 2 + s0 * s1 + s0 * s2 + s1 * s2) +
        d0 * d2 * s1 * s2 * (s0 + s1) * (s0 + s2)

/-- Control `L = 3`: exact verification of all 8 integer scaled spin moments `Z_3 * W(S)`
(including cancellation of `s_0 + s_1 + s_2` in `W({0, 1, 2})`). -/
theorem scaledSpinMomentInt_three :
    scaledSpinMomentInt 3 = scaledSpinThree := by
  have hrecPoly : ∀ S : Finset (Fin 3),
      sSumPoly 3 S * scaledSpinThree S =
        ∑ i ∈ S, dPoly 3 i * scaledSpinThree (lowerSubset S i) := by
    intro S
    have hsplit : ∀ b0 b1 b2 : Bool,
        (0 ∈ S ↔ b0 = true) → (1 ∈ S ↔ b1 = true) → (2 ∈ S ↔ b2 = true) →
        sSumPoly 3 S * scaledSpinThree S =
          ∑ i ∈ S, dPoly 3 i * scaledSpinThree (lowerSubset S i) := by
      intro b0 b1 b2 hb0 hb1 hb2
      have hSeq : S =
          (if b0 then {(0 : Fin 3)} else ∅) ∪
          (if b1 then {(1 : Fin 3)} else ∅) ∪
          (if b2 then {(2 : Fin 3)} else ∅) := by
        ext x
        fin_cases x <;> cases b0 <;> cases b1 <;> cases b2 <;> simp_all
      subst hSeq
      cases b0 <;> cases b1 <;> cases b2 <;>
        simp [sSumPoly, scaledSpinThree, lowerSubset] <;> ring
    exact hsplit (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S))
      (by simp) (by simp) (by simp)
  have hZf_ne : algebraMap (RatePoly 3) (RateField 3) (partitionPoly 3) ≠ 0 := fun h =>
    partitionPoly_ne_zero 3
      ((IsFractionRing.injective (RatePoly 3) (RateField 3)) (by simpa using h))
  let W3 : Finset (Fin 3) → RateField 3 :=
    fun S => algebraMap (RatePoly 3) (RateField 3) (scaledSpinThree S) /
      algebraMap (RatePoly 3) (RateField 3) (partitionPoly 3)
  have hW3_rec : SpinRecurrence 3 W3 := by
    intro S
    dsimp only [W3]
    have hR' :
        (∑ i ∈ S, dFrac 3 i *
            (algebraMap (RatePoly 3) (RateField 3) (scaledSpinThree (lowerSubset S i)) /
              algebraMap (RatePoly 3) (RateField 3) (partitionPoly 3))) =
          (∑ i ∈ S, dFrac 3 i *
              algebraMap (RatePoly 3) (RateField 3) (scaledSpinThree (lowerSubset S i))) /
            algebraMap (RatePoly 3) (RateField 3) (partitionPoly 3) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro i _; ring
    rw [hR']
    apply mul_left_cancel₀ hZf_ne
    have hL :
        algebraMap (RatePoly 3) (RateField 3) (partitionPoly 3) *
            (sSumFrac 3 S *
              (algebraMap (RatePoly 3) (RateField 3) (scaledSpinThree S) /
                algebraMap (RatePoly 3) (RateField 3) (partitionPoly 3))) =
          algebraMap (RatePoly 3) (RateField 3) (sSumPoly 3 S * scaledSpinThree S) := by
      rw [sSumFrac, map_mul]
      field_simp [hZf_ne]
    have hR :
        algebraMap (RatePoly 3) (RateField 3) (partitionPoly 3) *
            ((∑ i ∈ S, dFrac 3 i *
                algebraMap (RatePoly 3) (RateField 3) (scaledSpinThree (lowerSubset S i))) /
              algebraMap (RatePoly 3) (RateField 3) (partitionPoly 3)) =
          algebraMap (RatePoly 3) (RateField 3)
            (∑ i ∈ S, dPoly 3 i * scaledSpinThree (lowerSubset S i)) := by
      rw [mul_div_cancel₀ _ hZf_ne, map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [dFrac, map_mul]
    rw [hL, hR, hrecPoly S]
  have hW3_empty : W3 ∅ = stationarySpinMoment 3 ∅ := by
    rw [stationarySpinMoment_empty]
    dsimp only [W3]
    have h0 : scaledSpinThree ∅ = partitionPoly 3 := by
      rw [partitionPoly_three]
      simp [scaledSpinThree]
    rw [h0, div_self hZf_ne]
  have hW3_eq : W3 = stationarySpinMoment 3 :=
    spinRecurrence_unique 3 hW3_rec (stationarySpinMoment_recurrence 3) hW3_empty
  funext S
  apply IsFractionRing.injective (RatePoly 3) (RateField 3)
  rw [algebraMap_scaledSpinMomentInt, ← hW3_eq]
  dsimp only [W3]
  exact mul_div_cancel₀ _ hZf_ne

/-- Control `L = 3`: numerical evaluation `Z_3(1, 1, 1; 1, 1, 1) = 512`. -/
theorem evalReal_partitionPoly_three_ones :
    evalReal 3 (fun _ => 1) (fun _ => 1) (partitionPoly 3) = 512 := by
  rw [partitionPoly_three]
  simp only [map_mul, map_add, evalReal_sPoly]
  norm_num

/-- Control `L = 3`: disordered numerical evaluation `Z_3((1, 2, 3), (4, 5, 6)) = 846720`. -/
theorem evalReal_partitionPoly_three_disordered :
    evalReal 3 ![1, 2, 3] ![4, 5, 6] (partitionPoly 3) = 846720 := by
  rw [partitionPoly_three]
  simp only [map_mul, map_add, evalReal_sPoly, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

end

end AyyerGlauber
