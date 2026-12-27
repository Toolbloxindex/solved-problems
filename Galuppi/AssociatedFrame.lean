module

public import Galuppi.CechKoszul
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Associated-Point Local Frame Injection (`paper.tex` Section 3)

This module formalizes Section 3 of `paper.tex` verbatim, proving:
`r · h_Z(k) ≤ dim_ℂ im(H^0(ℙ^{n-1}, E(k)) → H^0(Z, E|_Z(k)))`
for every globally generated rank-`r` vector bundle `E` on `ℙ^{n-1}` (`h^0(E(k)) < ∞`)
and every `n`-tuple `F` of degree-`d` homogeneous forms.

Key steps:
1. Polynomial nonvanishing over the infinite field `ℂ` (`exists_eval_ne_zero_of_ne_zero`).
2. Per-chart associated primes `Ass(B_i)` of each affine coordinate ring `B_i = ChartQuot F hF i`
   are finite; each `P ∈ Ass(B_i)` extends to a maximal ideal of `ChartRing n {i}`, corresponding
   by the weak Nullstellensatz to a closed point `z_{i, P} ∈ D_+(x_i) ∩ Z`.
3. By global generation of `E` and polynomial nonvanishing of the product of framing determinants
   over all `(i, P)`, there exist `r` global sections `s_0, ..., s_{r-1} ∈ H^0(ℙ^{n-1}, E)` whose
   per-chart matrix `M_i ∈ M_r(B_i)` has determinant outside every `P ∈ Ass(B_i)`, hence a
   nonzerodivisor in `B_i`.
4. By `Matrix.adjugate_mul`, `M_i` is injective on `B_i^r` on every chart; twisting by `R_k`
   gives an injection `(R_k / (I_Z^{sat})_k)^r ↪ im(H^0(ℙ^{n-1}, E(k)) → H^0(Z, E|_Z(k)))`,
   yielding `r · h_Z(k) ≤ dim im(resBundle F hF E k)`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Ideal
open scoped BigOperators

namespace Galuppi

/-! ## 1. Polynomial nonvanishing over the infinite field `ℂ` -/

/-- Every nonzero polynomial in `ℂ[X_0, ..., X_{N-1}]` takes a nonzero value at some point in `ℂ^N`. -/
theorem exists_eval_ne_zero_of_ne_zero :
    ∀ {N : ℕ} {p : MvPolynomial (Fin N) ℂ}, p ≠ 0 → ∃ c : Fin N → ℂ, MvPolynomial.eval c p ≠ 0
  | 0, p, hp => by
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hp
    rw [MvPolynomial.eq_C_of_isEmpty p]
    have hcoeff : p.coeff 0 = MvPolynomial.eval Fin.elim0 p := by
      conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty p]
      simp
    rw [hcoeff, h0, map_zero]
  | N + 1, p, hp => by
    let Q : Polynomial (MvPolynomial (Fin N) ℂ) := MvPolynomial.finSuccEquiv ℂ N p
    have hQ : Q ≠ 0 := by
      intro h0
      apply hp
      exact (MvPolynomial.finSuccEquiv ℂ N).injective (by simpa [Q] using h0)
    have hcoeff_ne : ∃ m : ℕ, Q.coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hQ
      exact AddMonoidAlgebra.ext (Finsupp.ext fun m => by simpa using hall m)
    obtain ⟨m, hm⟩ := hcoeff_ne
    obtain ⟨c', hc'⟩ := exists_eval_ne_zero_of_ne_zero hm
    let q : Polynomial ℂ := Q.map (MvPolynomial.eval c')
    have hq_ne : q ≠ 0 := by
      intro h0
      have hcm := congr_arg (fun r : Polynomial ℂ => r.coeff m) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hcm
      exact hc' hcm
    -- Pick a natural number `t` not among the finitely many roots of `q`
    have hex_t : ∃ t : ℂ, q.eval t ≠ 0 := by
      by_contra hall
      push Not at hall
      let S : Finset ℂ := (Finset.range (q.roots.card + 1)).image (fun k : ℕ => (k : ℂ))
      have hcardS : S.card = q.roots.card + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have hsub : S.val ⊆ q.roots := by
        intro t ht
        rw [Polynomial.mem_roots hq_ne]
        exact hall t
      have hle : S.card ≤ q.roots.card := by
        have hsub' : S ⊆ q.roots.toFinset := fun t ht => Multiset.mem_toFinset.mpr (hsub ht)
        calc S.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub'
        _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      omega
    obtain ⟨t, ht⟩ := hex_t
    refine ⟨Fin.cons t c', ?_⟩
    have hev : MvPolynomial.eval (Fin.cons t c') p = q.eval t := by
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' c' t p
      simpa [q, Q, Polynomial.eval_map] using h1
    rw [hev]
    exact ht

/-- Finite-index version of polynomial nonvanishing over `ℂ`. -/
theorem exists_eval_ne_zero_of_ne_zero_fintype {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ c : σ → ℂ, MvPolynomial.eval c p ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let p' : MvPolynomial (Fin (Fintype.card σ)) ℂ := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    exact (MvPolynomial.renameEquiv ℂ e).injective (by simpa [p'] using h0)
  obtain ⟨c', hc'⟩ := exists_eval_ne_zero_of_ne_zero hp'
  refine ⟨c' ∘ e, ?_⟩
  have hev : MvPolynomial.eval (c' ∘ e) p = MvPolynomial.eval c' p' := by
    simp [p', MvPolynomial.eval_rename]
  rwa [hev]

/-! ## 2. Global sections framing all associated points of `Z` -/

/-- Pullback of a maximal ideal along a surjective ring homomorphism is maximal. -/
lemma isMaximal_comap_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) {M : Ideal S} (hM : M.IsMaximal) :
    (M.comap f).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by simpa using h1)), ?_⟩
  intro J x hle hx hxJ
  have hfx : f x ∉ M := hx
  have h1mem : (1 : S) ∈ M ⊔ Ideal.span {f x} := by
    have hne : M ⊔ Ideal.span {f x} ≠ M := fun heq =>
      hfx (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
    have htop' : M ⊔ Ideal.span {f x} = ⊤ := by
      by_contra hne_top
      exact hne (hM.eq_of_le hne_top le_sup_left).symm
    rw [htop']; trivial
  rw [Submodule.mem_sup] at h1mem
  obtain ⟨m, hm, s, hs, hms⟩ := h1mem
  rw [Ideal.mem_span_singleton] at hs
  obtain ⟨r, rfl⟩ := hs
  obtain ⟨a, rfl⟩ := hf m
  obtain ⟨b, rfl⟩ := hf r
  have hdiff : 1 - (a + x * b) ∈ M.comap f := by
    rw [Ideal.mem_comap, map_sub, map_one, map_add, map_mul, hms, sub_self]
    exact M.zero_mem
  have haJ : a ∈ J := hle hm
  have hxbJ : x * b ∈ J := J.mul_mem_right b hxJ
  have h1J : (1 - (a + x * b)) + (a + x * b) ∈ J := J.add_mem (hle hdiff) (J.add_mem haJ hxbJ)
  simpa using h1J

/-- For a globally generated rank-`r` vector bundle `E`, there exist `r` global sections
`s_0, ..., s_{r-1} ∈ H^0(ℙ^{n-1}, E)` whose local matrix `M_i` on every chart `D_+(x_i)` has
determinant that is a nonzerodivisor in `ChartQuot F hF i`. -/
theorem exists_associated_frame_sections {n r d : ℕ}
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (E : StandardBundle n r)
    (hGG : ∀ (i : Fin n) (z : Fin n → ℂ) (hz : z i ≠ 0) (w : Fin r → ℂ),
      ∃ s : CechH0 E 0,
        ∀ a : Fin r, chartEval i z hz (dehomogLaurent i 0 (s.1 (singletonSimplex i) a)) = w a) :
    ∃ s : Fin r → CechH0 E 0, ∀ (i : Fin n) (x : ChartQuot F hF i),
      Ideal.Quotient.mk (chartIdeal F hF i)
        (Matrix.of fun a b : Fin r =>
          dehomogLaurent i 0 ((s b).1 (singletonSimplex i) a)).det * x = 0 → x = 0 := by
  classical
  -- Collect all pairs `(i, P)` with `P ∈ Ass(ChartQuot F hF i)` into a finite set `assPairs`
  let assFin (i : Fin n) : Finset (Ideal (ChartQuot F hF i)) :=
    (associatedPrimes.finite (ChartQuot F hF i) (ChartQuot F hF i)).toFinset
  let assPairs : Finset (Σ i : Fin n, Ideal (ChartQuot F hF i)) :=
    Finset.univ.sigma assFin
  -- For each `q = ⟨i, P⟩ ∈ assPairs`, pick a closed point `z_q ∈ D_+(x_i) ∩ Z` with `ker(ev_{z_q}) ≥ P`
  have hpoint : ∀ q : { q // q ∈ assPairs },
      ∃ (z : Fin n → ℂ) (hz : z q.1.1 = 1),
        ∀ a : ChartRing n {q.1.1},
          chartEval q.1.1 z (by rw [hz]; exact one_ne_zero) a ≠ 0 →
            Ideal.Quotient.mk (chartIdeal F hF q.1.1) a ∉ q.1.2 := by
    intro ⟨⟨i, P⟩, hq⟩
    have hPass : P ∈ associatedPrimes (ChartQuot F hF i) (ChartQuot F hF i) := by
      have hmem := (Finset.mem_sigma.mp hq).2
      exact (associatedPrimes.finite (ChartQuot F hF i) (ChartQuot F hF i)).mem_toFinset.mp hmem
    have hPprime : P.IsPrime := (AssociatedPrimes.mem_iff.mp hPass).1
    obtain ⟨Mquot, hMquot, hPM⟩ := Ideal.exists_le_maximal P hPprime.ne_top
    let Mchart : Ideal (ChartRing n {i}) := Mquot.comap (Ideal.Quotient.mk (chartIdeal F hF i))
    have hMchart : Mchart.IsMaximal :=
      isMaximal_comap_of_surjective _ Ideal.Quotient.mk_surjective hMquot
    obtain ⟨z, hz, hMker⟩ := exists_closedPoint_of_isMaximal_chartRing i hMchart
    refine ⟨z, hz, fun a ha hPmem => ha ?_⟩
    have haM : a ∈ Mchart := hPM hPmem
    rw [hMker, RingHom.mem_ker] at haM
    exact haM
  choose zPt hzPt hzSpec using hpoint
  -- For each `q ∈ assPairs` and `b : Fin r`, choose a global section evaluating to `e_b` at `z_q`
  have hsec : ∀ (q : { q // q ∈ assPairs }) (b : Fin r),
      ∃ g : CechH0 E 0,
        ∀ a : Fin r,
          chartEval q.1.1 (zPt q) (by rw [hzPt q]; exact one_ne_zero)
            (dehomogLaurent q.1.1 0 (g.1 (singletonSimplex q.1.1) a)) =
          (Pi.single b (1 : ℂ) : Fin r → ℂ) a :=
    fun q b => hGG q.1.1 (zPt q) (by rw [hzPt q]; exact one_ne_zero) (Pi.single b (1 : ℂ))
  choose gSec hgSec using hsec
  -- Build universal `r`-tuples of linear combinations of `{gSec q b}` with coefficients `X (b, (q, b'))`
  let Idx := { q // q ∈ assPairs } × Fin r
  let detPoly (q : { q // q ∈ assPairs }) : MvPolynomial (Fin r × Idx) ℂ :=
    (Matrix.of fun a b : Fin r =>
      ∑ idx : Idx,
        MvPolynomial.C (chartEval q.1.1 (zPt q) (by rw [hzPt q]; exact one_ne_zero)
          (dehomogLaurent q.1.1 0 ((gSec idx.1 idx.2).1 (singletonSimplex q.1.1) a))) *
        MvPolynomial.X (b, idx)).det
  have hdet_ne : ∀ q : { q // q ∈ assPairs }, detPoly q ≠ 0 := by
    intro q h0
    let c₀ : Fin r × Idx → ℂ := fun p => if p.2 = (q, p.1) then 1 else 0
    have hev : MvPolynomial.eval c₀ (detPoly q) = 1 := by
      dsimp only [detPoly]
      have hmap : MvPolynomial.eval c₀
          (Matrix.of fun a b : Fin r =>
            ∑ idx : Idx,
              MvPolynomial.C (chartEval q.1.1 (zPt q) (by rw [hzPt q]; exact one_ne_zero)
                (dehomogLaurent q.1.1 0 ((gSec idx.1 idx.2).1 (singletonSimplex q.1.1) a))) *
              MvPolynomial.X (b, idx)).det =
          ((Matrix.of fun a b : Fin r =>
            ∑ idx : Idx,
              MvPolynomial.C (chartEval q.1.1 (zPt q) (by rw [hzPt q]; exact one_ne_zero)
                (dehomogLaurent q.1.1 0 ((gSec idx.1 idx.2).1 (singletonSimplex q.1.1) a))) *
              MvPolynomial.X (b, idx)).map (MvPolynomial.eval c₀)).det :=
        RingHom.map_det (MvPolynomial.eval c₀) _
      rw [hmap]
      have hmat1 : (Matrix.of fun a b : Fin r =>
            ∑ idx : Idx,
              MvPolynomial.C (chartEval q.1.1 (zPt q) (by rw [hzPt q]; exact one_ne_zero)
                (dehomogLaurent q.1.1 0 ((gSec idx.1 idx.2).1 (singletonSimplex q.1.1) a))) *
              MvPolynomial.X (b, idx)).map (MvPolynomial.eval c₀) = 1 := by
        ext a b
        simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, c₀, mul_ite, mul_one, mul_zero, Matrix.one_apply]
        rw [Finset.sum_eq_single (q, b)]
        · simp [hgSec q b a, Pi.single_apply]
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmat1, Matrix.det_one]
    rw [h0, map_zero] at hev
    exact zero_ne_one hev
  let prodPoly : MvPolynomial (Fin r × Idx) ℂ := ∏ q : { q // q ∈ assPairs }, detPoly q
  have hprod_ne : prodPoly ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => hdet_ne q
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_of_ne_zero_fintype hprod_ne
  -- Define the `r` chosen global sections `s b := ∑ idx, c (b, idx) • gSec idx.1 idx.2`
  let s : Fin r → CechH0 E 0 := fun b => ∑ idx : Idx, c (b, idx) • gSec idx.1 idx.2
  refine ⟨s, fun i x hx => ?_⟩
  by_contra hxne
  obtain ⟨P, hPass, hleP⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing
    (ChartQuot F hF i) x hxne
  have hmem_pairs : (⟨i, P⟩ : Σ i : Fin n, Ideal (ChartQuot F hF i)) ∈ assPairs :=
    Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
      (associatedPrimes.finite (ChartQuot F hF i) (ChartQuot F hF i)).mem_toFinset.mpr hPass⟩
  let q : { q // q ∈ assPairs } := ⟨⟨i, P⟩, hmem_pairs⟩
  have hdet_q_ne : MvPolynomial.eval c (detPoly q) ≠ 0 := by
    intro h0
    apply hc
    dsimp only [prodPoly]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ q) h0
  have hev_eq :
      chartEval i (zPt q) (by rw [hzPt q]; exact one_ne_zero)
        (Matrix.of fun a b : Fin r =>
          dehomogLaurent i 0 ((s b).1 (singletonSimplex i) a)).det =
      MvPolynomial.eval c (detPoly q) := by
    have hL : chartEval i (zPt q) (by rw [hzPt q]; exact one_ne_zero)
        (Matrix.of fun a b : Fin r =>
          dehomogLaurent i 0 ((s b).1 (singletonSimplex i) a)).det =
        ((Matrix.of fun a b : Fin r =>
          dehomogLaurent i 0 ((s b).1 (singletonSimplex i) a)).map
          (chartEval i (zPt q) (by rw [hzPt q]; exact one_ne_zero))).det :=
      RingHom.map_det (chartEval i (zPt q) (by rw [hzPt q]; exact one_ne_zero)).toRingHom _
    have hR : MvPolynomial.eval c (detPoly q) =
        ((Matrix.of fun a b : Fin r =>
          ∑ idx : Idx,
            MvPolynomial.C (chartEval q.1.1 (zPt q) (by rw [hzPt q]; exact one_ne_zero)
              (dehomogLaurent q.1.1 0 ((gSec idx.1 idx.2).1 (singletonSimplex q.1.1) a))) *
            MvPolynomial.X (b, idx)).map (MvPolynomial.eval c)).det :=
      RingHom.map_det (MvPolynomial.eval c) _
    rw [hL, hR]
    congr 1
    ext a b
    simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hdehom : dehomogLaurent i 0 ((s b).1 (singletonSimplex i) a) =
        ∑ idx : Idx, c (b, idx) • dehomogLaurent i 0 ((gSec idx.1 idx.2).1 (singletonSimplex i) a) := by
      apply Subtype.ext
      simp only [s, dehomogLaurent, LinearMap.coe_mk, AddHom.coe_mk,
        AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        Nat.cast_zero, neg_zero, laurentXPow_zero, mul_one]
    rw [hdehom, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hnotP : Ideal.Quotient.mk (chartIdeal F hF i)
      (Matrix.of fun a b : Fin r =>
        dehomogLaurent i 0 ((s b).1 (singletonSimplex i) a)).det ∉ P :=
    hzSpec q _ (by rw [hev_eq]; exact hdet_q_ne)
  apply hnotP
  apply hleP
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  exact hx

/-! ## 3. Twisting by `R_k` and main Section 3 lower bound -/

/-- Multiply a degree-0 global section `s ∈ H^0(ℙ^{n-1}, E)` by a degree-`k` homogeneous form
`h ∈ R_k`, yielding a global section in `H^0(ℙ^{n-1}, E(k))`. -/
def mulFormSection {n r k : ℕ} (E : StandardBundle n r) (s : CechH0 E 0) :
    MvPolynomial.homogeneousSubmodule (Fin n) ℂ k →ₗ[ℂ] CechH0 E (k : ℤ) where
  toFun h :=
    ⟨fun S a =>
      ⟨formToLaurent n h.1 * (s.1 S a).1, by
        intro α hα
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp
          (AddMonoidAlgebra.support_coeff_mul_subset (formToLaurent n h.1) (s.1 S a).1 hα)
        have hu' := formToLaurent_mem_laurentDeg h.2 S.1 u hu
        have hv' := (s.1 S a).2 v hv
        exact ⟨by rw [laurentDeg_add, hu'.1, hv'.1, add_zero],
          fun j hj => add_nonneg (hu'.2 j hj) (hv'.2 j hj)⟩⟩, by
      rw [CechH0, LinearMap.mem_ker]
      funext S a; apply Subtype.ext
      rw [cechDiff_apply_val]
      have hs0 : (cechDiff E 0 0 s.1 S a).1 = 0 := by
        have hm := LinearMap.mem_ker.mp s.2; rw [hm]; rfl
      rw [cechDiff_apply_val] at hs0
      have hfactor :
          (∑ x ∈ S.1.attach, altSign S.1 x.1 •
            ∑ b : Fin r, E.gMat S.minIdx (eraseSimplex S x.1 x.2).minIdx a b *
              (formToLaurent n h.1 * (s.1 (eraseSimplex S x.1 x.2) b).1)) =
          formToLaurent n h.1 *
            (∑ x ∈ S.1.attach, altSign S.1 x.1 •
              ∑ b : Fin r, E.gMat S.minIdx (eraseSimplex S x.1 x.2).minIdx a b *
                (s.1 (eraseSimplex S x.1 x.2) b).1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_smul_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ => by ring
      change (∑ x ∈ S.1.attach, altSign S.1 x.1 •
        ∑ b : Fin r, E.gMat S.minIdx (eraseSimplex S x.1 x.2).minIdx a b *
          (formToLaurent n h.1 * (s.1 (eraseSimplex S x.1 x.2) b).1)) = 0
      rw [hfactor, hs0, mul_zero]⟩
  map_add' h₁ h₂ := by
    apply Subtype.ext; funext S a; apply Subtype.ext
    change formToLaurent n (h₁.1 + h₂.1) * (s.1 S a).1 =
      formToLaurent n h₁.1 * (s.1 S a).1 + formToLaurent n h₂.1 * (s.1 S a).1
    rw [map_add, add_mul]
  map_smul' c h := by
    apply Subtype.ext; funext S a; apply Subtype.ext
    change formToLaurent n (c • h.1) * (s.1 S a).1 = c • (formToLaurent n h.1 * (s.1 S a).1)
    rw [map_smul, smul_mul_assoc]

private lemma adjugate_det_mul_eq_zero {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) (v : Fin r → R) (h : ∀ a, ∑ c, M a c * v c = 0)
    (b : Fin r) : M.det * v b = 0 := by
  have hMv : M.mulVec v = 0 := funext h
  have hadj : (M.adjugate * M).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hadj b

private lemma map_det_of_fun {R S : Type*} [CommRing R] [CommRing S] {r : ℕ}
    (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hmul : ∀ x y, f (x * y) = f x * f y)
    (M : Matrix (Fin r) (Fin r) R) :
    (M.map f).det = f M.det := by
  let hom : R →+* S :=
    { toFun := f, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd }
  exact (RingHom.map_det hom M).symm

private lemma finrank_pi_fin_ℂ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (r : ℕ) : Module.finrank ℂ (Fin r → V) = r * Module.finrank ℂ V := by
  let b := finBasisOfFinrankEqℂ V rfl
  let e : (Fin r → V) ≃ₗ[ℂ] (Fin r → Fin (Module.finrank ℂ V) → ℂ) :=
    LinearEquiv.piCongrRight fun _ => b.equivFun
  let e' : (Fin r → Fin (Module.finrank ℂ V) → ℂ) ≃ₗ[ℂ] (Fin r × Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g a b => g (a, b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [(e.trans e').finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- **Section 3 Main Inequality (`paper.tex` §3)**:
For any globally generated rank-`r` vector bundle `E` on `ℙ^{n-1}` with `dim H^0(E(k)) < ∞`,
`r · h_Z(k) ≤ dim_ℂ im(H^0(ℙ^{n-1}, E(k)) → H^0(Z, E|_Z(k)))`. -/
theorem finrank_resBundle_ge_rank_mul_hZ {n r d k : ℕ}
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (E : StandardBundle n r)
    (hGG : ∀ (i : Fin n) (z : Fin n → ℂ) (hz : z i ≠ 0) (w : Fin r → ℂ),
      ∃ s : CechH0 E 0,
        ∀ a : Fin r, chartEval i z hz (dehomogLaurent i 0 (s.1 (singletonSimplex i) a)) = w a)
    (hfin : FiniteDimensional ℂ (CechH0 E (k : ℤ))) :
    r * hZ F k ≤ Module.finrank ℂ (LinearMap.range (resBundle F hF E k)) := by
  obtain ⟨s, hs⟩ := exists_associated_frame_sections F hF E hGG
  -- Define `Φ : (Fin r → R_k) →ₗ[ℂ] CechH0 E k` sending `h ↦ ∑ b, h_b · s_b`
  let Φ : (Fin r → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) →ₗ[ℂ] CechH0 E (k : ℤ) :=
    { toFun := fun h => ∑ b : Fin r, mulFormSection E (s b) (h b)
      map_add' := fun h₁ h₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c h => by
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul, ← Finset.smul_sum] }
  let eH0 := (finBasisOfFinrankEqℂ (CechH0 E (k : ℤ)) rfl).equivFun
  let fFin : (Fin (Module.finrank ℂ (CechH0 E (k : ℤ))) → ℂ) →ₗ[ℂ] CechH0BundleZ F hF E k :=
    (resBundle F hF E k).comp eH0.symm.toLinearMap
  have hrange_eq : LinearMap.range fFin = LinearMap.range (resBundle F hF E k) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨eH0.symm x, rfl⟩
    · rintro ⟨s', rfl⟩; exact ⟨eH0 s', by simp [fFin]⟩
  let qMap := Submodule.mkQ (LinearMap.ker fFin)
  let Ψ : (Fin r → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) →ₗ[ℂ]
      ((Fin (Module.finrank ℂ (CechH0 E (k : ℤ))) → ℂ) ⧸ LinearMap.ker fFin) :=
    qMap.comp (eH0.toLinearMap.comp Φ)
  -- Compute `ker Ψ`: `Ψ h = 0 ↔ ∀ b, h b ∈ satIdealDeg F k`
  let K_prod : Submodule ℂ (Fin r → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :=
    { carrier := { h | ∀ b : Fin r, h b ∈ satIdealDeg F k }
      add_mem' := fun {h₁ h₂} H₁ H₂ b => (satIdealDeg F k).add_mem (H₁ b) (H₂ b)
      zero_mem' := fun _ => (satIdealDeg F k).zero_mem
      smul_mem' := fun c {h} H b => (satIdealDeg F k).smul_mem c (H b) }
  have hker_eq : LinearMap.ker Ψ = K_prod := by
    ext h
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (eH0 (Φ h)) =
        (0 : (Fin (Module.finrank ℂ (CechH0 E (k : ℤ))) → ℂ) ⧸ LinearMap.ker fFin) ↔
      ∀ b : Fin r, h b ∈ satIdealDeg F k
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    change resBundle F hF E k (eH0.symm (eH0 (Φ h))) = 0 ↔ ∀ b : Fin r, h b ∈ satIdealDeg F k
    rw [eH0.symm_apply_apply]
    -- Expand `resBundle (Φ h)` on each chart `i` in terms of `M_i`
    have hcomp_eq : ∀ (i : Fin n) (a : Fin r),
        (resBundle F hF E k (Φ h)).1 i a =
        ∑ b : Fin r,
          Ideal.Quotient.mk (chartIdeal F hF i)
            (dehomogLaurent i 0 ((s b).1 (singletonSimplex i) a)) *
          Ideal.Quotient.mk (chartIdeal F hF i) (dehomogChart i k (h b).1 (h b).2) := by
      intro i a
      change Ideal.Quotient.mk (chartIdeal F hF i)
          (dehomogLaurent i k ((∑ b : Fin r, mulFormSection E (s b) (h b)).1 (singletonSimplex i) a)) = _
      have hdehom : dehomogLaurent i k
            ((∑ b : Fin r, mulFormSection E (s b) (h b)).1 (singletonSimplex i) a) =
          ∑ b : Fin r, dehomogLaurent i 0 ((s b).1 (singletonSimplex i) a) *
            dehomogChart i k (h b).1 (h b).2 := by
        apply Subtype.ext
        simp only [dehomogLaurent, dehomogChart, dehomog, LinearMap.coe_mk, AddHom.coe_mk,
          AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Subalgebra.coe_mul, Finset.sum_mul,
          Nat.cast_zero, neg_zero, laurentXPow_zero, mul_one]
        refine Finset.sum_congr rfl fun b _ => ?_
        change formToLaurent n (h b).1 * ((s b).1 (singletonSimplex i) a).1 * laurentXPow i (-(k : ℤ)) =
          ((s b).1 (singletonSimplex i) a).1 * (formToLaurent n (h b).1 * laurentXPow i (-(k : ℤ)))
        ring
      rw [hdehom, map_sum]
      refine Finset.sum_congr rfl fun b _ => map_mul _ _ _
    constructor
    · intro h0 b
      change (h b).1 ∈ satIdeal F
      rw [mem_satIdeal_iff_forall_dehomog hF (h b).2]
      intro i
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      let Mi : Matrix (Fin r) (Fin r) (ChartRing n {i}) :=
        Matrix.of fun a c : Fin r => dehomogLaurent i 0 ((s c).1 (singletonSimplex i) a)
      let Mq : Matrix (Fin r) (Fin r) (ChartQuot F hF i) :=
        Mi.map (Ideal.Quotient.mk (chartIdeal F hF i))
      let v : Fin r → ChartQuot F hF i :=
        fun c => Ideal.Quotient.mk (chartIdeal F hF i) (dehomogChart i k (h c).1 (h c).2)
      have hMv : ∀ a : Fin r, ∑ c : Fin r, Mq a c * v c = 0 := by
        intro a
        have ha0 : (resBundle F hF E k (Φ h)).1 i a = 0 :=
          congr_fun (congr_fun (congr_arg Subtype.val h0) i) a
        rw [hcomp_eq i a] at ha0
        exact ha0
      have hdet_vb : Mq.det * v b = 0 := adjugate_det_mul_eq_zero Mq v hMv b
      have hdet_eq : Mq.det = Ideal.Quotient.mk (chartIdeal F hF i) Mi.det :=
        map_det_of_fun (Ideal.Quotient.mk (chartIdeal F hF i))
          rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) Mi
      rw [hdet_eq] at hdet_vb
      exact hs i (v b) hdet_vb
    · intro hsat
      apply Subtype.ext; funext i a
      rw [hcomp_eq i a]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hmem : dehomogChart i k (h b).1 (h b).2 ∈ chartIdeal F hF i :=
        (mem_satIdeal_iff_forall_dehomog hF (h b).2).mp (hsat b) i
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, mul_zero]
  -- Quotient of `Fin r → R_k` by `K_prod` is canonically isomorphic to `Fin r → (R_k ⧸ satIdealDeg F k)`
  let eQuot : ((Fin r → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) ⧸ K_prod) ≃ₗ[ℂ]
      (Fin r → (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k ⧸ satIdealDeg F k)) := by
    let f : (Fin r → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) →ₗ[ℂ]
        (Fin r → (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k ⧸ satIdealDeg F k)) :=
      { toFun := fun h b => Submodule.Quotient.mk (h b)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hkerf : LinearMap.ker f = K_prod := by
      ext h
      rw [LinearMap.mem_ker]
      change (fun b => Submodule.Quotient.mk (h b)) = 0 ↔ ∀ b : Fin r, h b ∈ satIdealDeg F k
      simp [funext_iff, Submodule.Quotient.mk_eq_zero]
    have hsurjf : Function.Surjective f := fun y => by
      choose h hh using fun b : Fin r => Submodule.Quotient.mk_surjective (satIdealDeg F k) (y b)
      exact ⟨h, funext hh⟩
    exact (Submodule.quotEquivOfEq K_prod (LinearMap.ker f) hkerf.symm).trans
      (f.quotKerEquivOfSurjective hsurjf)
  -- Lift `Ψ` to an injection `((Fin r → R_k) ⧸ K_prod) →ₗ[ℂ] ((Fin M → ℂ) ⧸ ker fFin)`
  let lifted : ((Fin r → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) ⧸ K_prod) →ₗ[ℂ]
      ((Fin (Module.finrank ℂ (CechH0 E (k : ℤ))) → ℂ) ⧸ LinearMap.ker fFin) :=
    K_prod.liftQ Ψ (le_of_eq hker_eq.symm)
  have hinj : Function.Injective lifted := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot' _ _ hker_eq.symm]
  have hfin_dom : Module.finrank ℂ
      ((Fin r → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) ⧸ K_prod) = r * hZ F k := by
    rw [eQuot.finrank_eq, finrank_pi_fin_ℂ r, hZ]
  rw [← hrange_eq, finrank_range_eq_finrank_quotKer_monoid fFin, ← hfin_dom]
  exact LinearMap.finrank_le_finrank_of_injective hinj

end Galuppi
