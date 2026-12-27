module

public import RSWShuffling.ForwardCommute

@[expose] public section

/-!
# Pair Representations, Contrast Subspaces, and Placement Operators

This module defines:
- the permutation representation `rhoOrd n` on ordered pairs of distinct positions;
- the symmetric (`ε = 1`, `V^+`) and alternating (`ε = -1`, `V^-`) pair spaces on `PairIdx n → ℝ`,
  together with `S_n`-equivariant injective embeddings into `OrderedPair n → ℝ`;
- the standard permutation representation `rhoStd n` on `Fin n → ℝ` and zero-sum subspace `V_0(n)`;
- the orthogonal projectors `projU n` (`V^+ → U`) and `projW n` (`V^- → W`), their self-adjointness,
  idempotence, and `S_n`-equivariance;
- the canonical vectors `dVec`, `wVec = projU dVec`, `fVec`, `gVec = projW fVec` with exact
  coordinate and norm formulas;
- the placement Gram identity `D_lam * <u, A_lam v> = <K_lam^T u, K_lam^T v>`.
-/

namespace RSWShuffling

open Finset BigOperators

/-- Ordered pairs of distinct positions `(i, j)` in `Fin n`. -/
abbrev OrderedPair (n : ℕ) := { p : Fin n × Fin n // p.1 ≠ p.2 }

/-- Strictly increasing pairs `(i, j)` (`i < j`) in `Fin n`. -/
abbrev PairIdx (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Vector space `V^+` or `V^-` on strictly increasing pairs of `Fin n`. -/
abbrev PairVec (n : ℕ) := PairIdx n → ℝ

/-- Standard Euclidean inner product on `PairVec n`. -/
def pairDot {n : ℕ} (u v : PairVec n) : ℝ :=
  ∑ p : PairIdx n, u p * v p

lemma pairDot_comm {n : ℕ} (u v : PairVec n) : pairDot u v = pairDot v u := by
  unfold pairDot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma pairDot_add_left {n : ℕ} (u₁ u₂ v : PairVec n) :
    pairDot (u₁ + u₂) v = pairDot u₁ v + pairDot u₂ v := by
  simp [pairDot, add_mul, Finset.sum_add_distrib]

lemma pairDot_add_right {n : ℕ} (u v₁ v₂ : PairVec n) :
    pairDot u (v₁ + v₂) = pairDot u v₁ + pairDot u v₂ := by
  simp [pairDot, mul_add, Finset.sum_add_distrib]

lemma pairDot_smul_left {n : ℕ} (c : ℝ) (u v : PairVec n) :
    pairDot (c • u) v = c * pairDot u v := by
  simp [pairDot, Finset.mul_sum, mul_assoc]

lemma pairDot_smul_right {n : ℕ} (c : ℝ) (u v : PairVec n) :
    pairDot u (c • v) = c * pairDot u v := by
  simp [pairDot, Finset.mul_sum]; congr 1; ext p; ring

lemma pairDot_sub_left {n : ℕ} (u₁ u₂ v : PairVec n) :
    pairDot (u₁ - u₂) v = pairDot u₁ v - pairDot u₂ v := by
  simp [pairDot, sub_mul, Finset.sum_sub_distrib]

lemma pairDot_sub_right {n : ℕ} (u v₁ v₂ : PairVec n) :
    pairDot u (v₁ - v₂) = pairDot u v₁ - pairDot u v₂ := by
  simp [pairDot, mul_sub, Finset.sum_sub_distrib]

lemma pairDot_self_nonneg {n : ℕ} (u : PairVec n) : 0 ≤ pairDot u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma pairDot_self_eq_zero_iff {n : ℕ} (u : PairVec n) : pairDot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext p
    have h0 : u p * u p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => mul_self_nonneg (u q))).mp h p (Finset.mem_univ p)
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp [pairDot]

/-- Basis vector `e_{i, j}` in `PairVec n` for `i < j`. -/
def pairBasis {n : ℕ} (p : PairIdx n) : PairVec n :=
  fun q => if q = p then 1 else 0

lemma pairDot_pairBasis_left {n : ℕ} (p : PairIdx n) (v : PairVec n) :
    pairDot (pairBasis p) v = v p := by
  unfold pairDot pairBasis
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- Extend a vector `v : PairVec n` to all pairs `(i, j)` with `v(j, i) = eps * v(i, j)` and `v(i, i) = 0`. -/
def pairExt {n : ℕ} (eps : ℝ) (v : PairVec n) (i j : Fin n) : ℝ :=
  if hij : i < j then v ⟨(i, j), hij⟩
  else if hji : j < i then eps * v ⟨(j, i), hji⟩
  else 0

lemma pairExt_lt {n : ℕ} (eps : ℝ) (v : PairVec n) {i j : Fin n} (hij : i < j) :
    pairExt eps v i j = v ⟨(i, j), hij⟩ := by
  simp [pairExt, hij]

lemma pairExt_gt {n : ℕ} (eps : ℝ) (v : PairVec n) {i j : Fin n} (hji : j < i) :
    pairExt eps v i j = eps * v ⟨(j, i), hji⟩ := by
  simp [pairExt, not_lt_of_gt hji, hji]

lemma pairExt_self {n : ℕ} (eps : ℝ) (v : PairVec n) (i : Fin n) :
    pairExt eps v i i = 0 := by
  simp [pairExt]

lemma pairExt_swap {n : ℕ} {eps : ℝ} (heps : eps * eps = 1) (v : PairVec n) (i j : Fin n) :
    pairExt eps v j i = eps * pairExt eps v i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pairExt_lt eps v hij, pairExt_gt eps v hij]
  · simp [pairExt_self]
  · rw [pairExt_gt eps v hji, pairExt_lt eps v hji, ← mul_assoc, heps, one_mul]

lemma pairExt_add {n : ℕ} (eps : ℝ) (u v : PairVec n) (i j : Fin n) :
    pairExt eps (u + v) i j = pairExt eps u i j + pairExt eps v i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [pairExt_lt eps _ hij]
  · simp [pairExt_self]
  · simp [pairExt_gt eps _ hji, mul_add]

lemma pairExt_smul {n : ℕ} (eps c : ℝ) (v : PairVec n) (i j : Fin n) :
    pairExt eps (c • v) i j = c * pairExt eps v i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [pairExt_lt eps _ hij]
  · simp [pairExt_self]
  · simp [pairExt_gt eps _ hji, mul_left_comm]

lemma rhoOrd_map_one (n : ℕ) :
    ({ toFun := fun (f : OrderedPair n → ℝ) p => f ⟨((1 : Equiv.Perm (Fin n))⁻¹ p.1.1, (1 : Equiv.Perm (Fin n))⁻¹ p.1.2), fun h => p.2 ((1 : Equiv.Perm (Fin n))⁻¹.injective h)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) = 1 := by
  apply LinearMap.ext; intro f; funext p; simp

lemma rhoOrd_map_mul (n : ℕ) (u v : Equiv.Perm (Fin n)) :
    ({ toFun := fun (f : OrderedPair n → ℝ) p => f ⟨((u * v)⁻¹ p.1.1, (u * v)⁻¹ p.1.2), fun h => p.2 ((u * v)⁻¹.injective h)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) =
    ({ toFun := fun (f : OrderedPair n → ℝ) p => f ⟨(u⁻¹ p.1.1, u⁻¹ p.1.2), fun h => p.2 (u⁻¹.injective h)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) *
    ({ toFun := fun (f : OrderedPair n → ℝ) p => f ⟨(v⁻¹ p.1.1, v⁻¹ p.1.2), fun h => p.2 (v⁻¹.injective h)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) := by
  apply LinearMap.ext; intro f; funext p; simp [Equiv.Perm.mul_apply, mul_inv_rev]

/-- The permutation representation of `S_n` on ordered pairs of distinct positions `OrderedPair n → ℝ`. -/
noncomputable def rhoOrd (n : ℕ) :
    Equiv.Perm (Fin n) →* ((OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) where
  toFun w :=
    { toFun := fun f p => f ⟨(w⁻¹ p.1.1, w⁻¹ p.1.2), fun h => p.2 (w⁻¹.injective h)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := rhoOrd_map_one n
  map_mul' := rhoOrd_map_mul n

/-- The orthogonal representation of `S_n` on `V^+` (`eps = 1`) and `V^-` (`eps = -1`). -/
noncomputable def rhoPair (n : ℕ) (eps : ℝ) (heps : eps * eps = 1) :
    Equiv.Perm (Fin n) →* (PairVec n →ₗ[ℝ] PairVec n) where
  toFun w :=
    { toFun := fun v p => pairExt eps v (w⁻¹ p.1.1) (w⁻¹ p.1.2)
      map_add' := fun u v => by funext p; exact pairExt_add eps u v _ _
      map_smul' := fun c v => by funext p; exact pairExt_smul eps c v _ _ }
  map_one' := by
    apply LinearMap.ext; intro v; funext p
    simp [pairExt_lt eps v p.2]
  map_mul' u v := by
    apply LinearMap.ext; intro f; funext p
    change pairExt eps f ((u * v)⁻¹ p.1.1) ((u * v)⁻¹ p.1.2) =
      pairExt eps (fun q => pairExt eps f (v⁻¹ q.1.1) (v⁻¹ q.1.2)) (u⁻¹ p.1.1) (u⁻¹ p.1.2)
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hne : u⁻¹ p.1.1 ≠ u⁻¹ p.1.2 := fun h => (ne_of_lt p.2) (u⁻¹.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [pairExt_lt eps _ hlt]
    · rw [pairExt_gt eps _ hgt]
      exact pairExt_swap heps f (v⁻¹ (u⁻¹ p.1.2)) (v⁻¹ (u⁻¹ p.1.1))

lemma rhoPair_ext {n : ℕ} {eps : ℝ} (heps : eps * eps = 1) (w : Equiv.Perm (Fin n))
    (v : PairVec n) (i j : Fin n) :
    pairExt eps (rhoPair n eps heps w v) i j = pairExt eps v (w⁻¹ i) (w⁻¹ j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pairExt_lt eps _ hij]; rfl
  · simp [pairExt_self]
  · rw [pairExt_gt eps _ hji]
    change eps * pairExt eps v (w⁻¹ j) (w⁻¹ i) = pairExt eps v (w⁻¹ i) (w⁻¹ j)
    rw [pairExt_swap heps v (w⁻¹ i) (w⁻¹ j), ← mul_assoc, heps, one_mul]

/-- The `S_n`-equivariant embedding of `PairVec n` into `OrderedPair n → ℝ`. -/
def embedPairToOrd (n : ℕ) (eps : ℝ) : PairVec n →ₗ[ℝ] (OrderedPair n → ℝ) where
  toFun v p := pairExt eps v p.1.1 p.1.2
  map_add' u v := by funext p; exact pairExt_add eps u v _ _
  map_smul' c v := by funext p; exact pairExt_smul eps c v _ _

lemma embedPairToOrd_injective (n : ℕ) (eps : ℝ) :
    Function.Injective (embedPairToOrd n eps) := by
  intro u v h
  funext p
  have hp := congrFun h ⟨p.1, ne_of_lt p.2⟩
  simpa [embedPairToOrd, pairExt_lt eps _ p.2] using hp

lemma embedPairToOrd_equivariant (n : ℕ) {eps : ℝ} (heps : eps * eps = 1)
    (w : Equiv.Perm (Fin n)) (v : PairVec n) :
    rhoOrd n w (embedPairToOrd n eps v) = embedPairToOrd n eps (rhoPair n eps heps w v) := by
  funext p
  simp only [rhoOrd, embedPairToOrd, LinearMap.coe_mk, AddHom.coe_mk]
  exact (rhoPair_ext heps w v p.1.1 p.1.2).symm

lemma embedPairToOrd_evalRep (n : ℕ) {eps : ℝ} (heps : eps * eps = 1)
    (x : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) (v : PairVec n) :
    evalRep (rhoOrd n) x (embedPairToOrd n eps v) =
      embedPairToOrd n eps (evalRep (rhoPair n eps heps) x v) := by
  simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [embedPairToOrd_equivariant]

/-- If `nu_lam` and `nu_gam` fail to commute on `V^+` (`eps = 1`) or `V^-` (`eps = -1`),
then they fail to commute on `OrderedPair n → ℝ` AND in `ℂ[S_n]`. -/
theorem noncomm_ord_and_complex_of_pair {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (lam gam : Nat.Partition n)
    (hneq : evalRep (rhoPair n eps heps) (nu ℝ lam) * evalRep (rhoPair n eps heps) (nu ℝ gam) ≠
            evalRep (rhoPair n eps heps) (nu ℝ gam) * evalRep (rhoPair n eps heps) (nu ℝ lam)) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  have hord : evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) := by
    intro heq
    apply hneq
    apply LinearMap.ext; intro v; funext p
    have hv := congrArg (fun f : (OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ) =>
      f (embedPairToOrd n eps v)) heq
    simp only [mul_apply_eq_comp] at hv
    rw [embedPairToOrd_evalRep n heps, embedPairToOrd_evalRep n heps,
      embedPairToOrd_evalRep n heps, embedPairToOrd_evalRep n heps] at hv
    have hinj := embedPairToOrd_injective n eps hv
    exact congrFun hinj p
  refine ⟨hord, ?_⟩
  intro hcommC
  have hcommR : nu ℝ lam * nu ℝ gam = nu ℝ gam * nu ℝ lam :=
    (nu_comm_complex_iff_real lam gam).mp hcommC
  apply hord
  rw [← evalRep_mul, ← evalRep_mul, hcommR]

/-- Orthogonality of `rhoPair n eps` (`eps^2 = 1`): `<rho(w) u, rho(w) v> = <u, v>`. -/
lemma pairDot_rhoPair {n : ℕ} {eps : ℝ} (heps : eps * eps = 1) (w : Equiv.Perm (Fin n))
    (u v : PairVec n) :
    pairDot (rhoPair n eps heps w u) (rhoPair n eps heps w v) = pairDot u v := by
  -- Express pairDot as (1/2) * ∑ i, ∑ j, pairExt eps u i j * pairExt eps v i j!
  have hdouble : ∀ a b : PairVec n,
      2 * pairDot a b = ∑ i : Fin n, ∑ j : Fin n, pairExt eps a i j * pairExt eps b i j := by
    intro a b
    -- Split sum over (i, j) into i < j, j < i, i = j
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, pairExt eps a i j * pairExt eps b i j) =
        (∑ p : Fin n × Fin n, if p.1 < p.2 then pairExt eps a p.1 p.2 * pairExt eps b p.1 p.2 else 0) +
        (∑ p : Fin n × Fin n, if p.2 < p.1 then pairExt eps a p.1 p.2 * pairExt eps b p.1 p.2 else 0) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [heq, pairExt_self]
      · simp [hgt, not_lt_of_gt hgt]
    rw [hsplit]
    have hlt_eq : (∑ p : Fin n × Fin n, if p.1 < p.2 then pairExt eps a p.1 p.2 * pairExt eps b p.1 p.2 else 0) =
        pairDot a b := by
      rw [← Finset.sum_filter]
      unfold pairDot
      refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro q _; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        rw [pairExt_lt eps a hlt, pairExt_lt eps b hlt]
    have hgt_eq : (∑ p : Fin n × Fin n, if p.2 < p.1 then pairExt eps a p.1 p.2 * pairExt eps b p.1 p.2 else 0) =
        pairDot a b := by
      rw [← Finset.sum_filter]
      unfold pairDot
      refine Finset.sum_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ h
        have h1 := congrArg Subtype.val h
        exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
      · intro q _; exact ⟨(q.1.2, q.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        rw [pairExt_gt eps a hgt, pairExt_gt eps b hgt]
        calc eps * a ⟨(p.2, p.1), hgt⟩ * (eps * b ⟨(p.2, p.1), hgt⟩)
            = (eps * eps) * (a ⟨(p.2, p.1), hgt⟩ * b ⟨(p.2, p.1), hgt⟩) := by ring
          _ = a ⟨(p.2, p.1), hgt⟩ * b ⟨(p.2, p.1), hgt⟩ := by rw [heps, one_mul]
    rw [hlt_eq, hgt_eq]; ring
  have h2 : 2 * pairDot (rhoPair n eps heps w u) (rhoPair n eps heps w v) = 2 * pairDot u v := by
    rw [hdouble, hdouble]
    simp_rw [rhoPair_ext heps w]
    refine Fintype.sum_equiv w⁻¹ _ _ fun i => ?_
    exact Fintype.sum_equiv w⁻¹ _ _ fun j => rfl
  linarith

lemma pairDot_rhoPair_adj {n : ℕ} {eps : ℝ} (heps : eps * eps = 1) (w : Equiv.Perm (Fin n))
    (u v : PairVec n) :
    pairDot (rhoPair n eps heps w u) v = pairDot u (rhoPair n eps heps w⁻¹ v) := by
  have h := pairDot_rhoPair heps w⁻¹ (rhoPair n eps heps w u) v
  have hcomp : rhoPair n eps heps w⁻¹ (rhoPair n eps heps w u) = u := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  rw [hcomp] at h
  exact h.symm

lemma pairDot_evalRep_adj {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (x : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) (u v : PairVec n) :
    pairDot (evalRep (rhoPair n eps heps) x u) v =
      pairDot u (evalRep (rhoPair n eps heps) (starAlg x) v) := by
  simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply]
  have hsumL : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → PairVec n),
      pairDot (∑ w ∈ s, f w) v = ∑ w ∈ s, pairDot (f w) v := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [pairDot]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_left, ih]
  have hsumR : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → PairVec n),
      pairDot u (∑ w ∈ s, f w) = ∑ w ∈ s, pairDot u (f w) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [pairDot]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_right, ih]
  rw [hsumL, hsumR]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun w => ?_
  simp only [Equiv.inv_apply, starAlg_coeff, inv_inv, pairDot_smul_left, pairDot_smul_right,
    pairDot_rhoPair_adj]

/-- The pair-space operator `A_lam = rhoPair(nu_lam)` on `V^+` (`eps = 1`) or `V^-` (`eps = -1`). -/
noncomputable def A_op (n : ℕ) (eps : ℝ) (heps : eps * eps = 1) (lam : Nat.Partition n) :
    PairVec n →ₗ[ℝ] PairVec n :=
  evalRep (rhoPair n eps heps) (nu ℝ lam)

/-- Self-adjointness of `A_op`: `<A_lam u, v> = <u, A_lam v>`. -/
lemma pairDot_A_op_symm (n : ℕ) {eps : ℝ} (heps : eps * eps = 1) (lam : Nat.Partition n)
    (u v : PairVec n) :
    pairDot (A_op n eps heps lam u) v = pairDot u (A_op n eps heps lam v) := by
  unfold A_op
  rw [pairDot_evalRep_adj, starAlg_nu]

/-- Gram identity (`eq:H1`) on `V^+` and `V^-`:
`D_lam * <u, A_lam v> = <K_lam^T u, K_lam^T v>`, where
`K_lam^T x = ∑_{w : LabeledWord} rho(w⁻¹) x`. -/
theorem pairDot_A_op_gram (n : ℕ) {eps : ℝ} (heps : eps * eps = 1) (lam : Nat.Partition n)
    (u v : PairVec n) :
    (D_factor lam : ℝ) * pairDot u (A_op n eps heps lam v) =
      pairDot (evalRep (rhoPair n eps heps) (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) u)
              (evalRep (rhoPair n eps heps) (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) v) := by
  have hfac := placement_factorization ℝ lam
  have hstarK : starAlg (K_elem ℝ (sortedParts lam) (sortedParts_sum lam)) =
      K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam) := by
    ext w
    rw [starAlg_coeff]
    unfold K_elem K_elem_adj
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.single_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hiff : u.1 = w⁻¹ ↔ u.1⁻¹ = w := by
      constructor <;> intro h
      · rw [← inv_inv w, ← h]
      · rw [← h, inv_inv]
    simp [hiff]
  calc (D_factor lam : ℝ) * pairDot u (A_op n eps heps lam v)
      = pairDot u (evalRep (rhoPair n eps heps) ((D_factor lam : ℝ) • nu ℝ lam) v) := by
          rw [evalRep_smul, LinearMap.smul_apply, pairDot_smul_right]; rfl
    _ = pairDot u (evalRep (rhoPair n eps heps)
          (K_elem ℝ (sortedParts lam) (sortedParts_sum lam) *
           K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) v) := by rw [hfac]
    _ = pairDot u (evalRep (rhoPair n eps heps) (K_elem ℝ (sortedParts lam) (sortedParts_sum lam))
          (evalRep (rhoPair n eps heps) (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) v)) := by
          rw [evalRep_mul, mul_apply_eq_comp]
    _ = pairDot (evalRep (rhoPair n eps heps) (starAlg (K_elem ℝ (sortedParts lam) (sortedParts_sum lam))) u)
          (evalRep (rhoPair n eps heps) (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) v) := by
          rw [pairDot_comm, pairDot_evalRep_adj, pairDot_comm]
    _ = pairDot (evalRep (rhoPair n eps heps) (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) u)
          (evalRep (rhoPair n eps heps) (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) v) := by
          rw [hstarK]

/-! ### Standard Representation `V_0(n)` -/

/-- Standard permutation representation of `S_n` on `Fin n → ℝ`. -/
noncomputable def rhoStd (n : ℕ) :
    Equiv.Perm (Fin n) →* ((Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) where
  toFun w :=
    { toFun := fun x i => x (w⁻¹ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext x i; simp
  map_mul' u v := by ext x i; simp [Equiv.Perm.mul_apply, mul_inv_rev]

/-- Zero-sum subspace `V_0(n) = {x : Fin n → ℝ | ∑ i, x i = 0}`. -/
def isInV0 {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∑ i : Fin n, x i = 0

lemma rhoStd_preserves_V0 {n : ℕ} (w : Equiv.Perm (Fin n)) {x : Fin n → ℝ} (hx : isInV0 x) :
    isInV0 (rhoStd n w x) := by
  unfold isInV0 at hx ⊢
  change ∑ i : Fin n, x (w⁻¹ i) = 0
  rw [Fintype.sum_equiv w⁻¹ _ _ (fun _ => rfl)]
  exact hx

/-! ### Contrast Subspaces `U ⊂ V^+` and `W ⊂ V^-` and Orthogonal Projectors -/

/-- Vertex sum `r_i(f) = ∑_{j ≠ i} f_{i, j}` for `f ∈ V^+` (`eps = 1`) or `V^-` (`eps = -1`). -/
def vertexSum {n : ℕ} (eps : ℝ) (f : PairVec n) (i : Fin n) : ℝ :=
  ∑ j : Fin n, pairExt eps f i j

lemma vertexSum_add {n : ℕ} (eps : ℝ) (f g : PairVec n) (i : Fin n) :
    vertexSum eps (f + g) i = vertexSum eps f i + vertexSum eps g i := by
  unfold vertexSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pairExt; split_ifs <;> simp [mul_add]

lemma vertexSum_smul {n : ℕ} (eps c : ℝ) (f : PairVec n) (i : Fin n) :
    vertexSum eps (c • f) i = c * vertexSum eps f i := by
  unfold vertexSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pairExt; split_ifs <;> simp [mul_left_comm]

lemma vertexSum_rhoPair {n : ℕ} {eps : ℝ} (heps : eps * eps = 1) (w : Equiv.Perm (Fin n))
    (f : PairVec n) (i : Fin n) :
    vertexSum eps (rhoPair n eps heps w f) i = vertexSum eps f (w⁻¹ i) := by
  unfold vertexSum
  simp_rw [rhoPair_ext heps w]
  exact Fintype.sum_equiv w⁻¹ _ _ fun _ => rfl

/-- Total sum `∑_i r_i(f) = 2 * ∑_{i<j} f_{ij}` for `V^+` (`eps = 1`), and `0` for `V^-` (`eps = -1`). -/
lemma sum_vertexSum_plus {n : ℕ} (f : PairVec n) :
    ∑ i : Fin n, vertexSum 1 f i = 2 * ∑ p : PairIdx n, f p := by
  unfold vertexSum
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, pairExt 1 f i j) =
      (∑ p : Fin n × Fin n, if p.1 < p.2 then pairExt 1 f p.1 p.2 else 0) +
      (∑ p : Fin n × Fin n, if p.2 < p.1 then pairExt 1 f p.1 p.2 else 0) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [heq, pairExt_self]
    · simp [hgt, not_lt_of_gt hgt]
  rw [hsplit]
  have h1 : (∑ p : Fin n × Fin n, if p.1 < p.2 then pairExt 1 f p.1 p.2 else 0) = ∑ p : PairIdx n, f p := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro q _; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
    · intro p hp; rw [pairExt_lt 1 f (Finset.mem_filter.mp hp).2]
  have h2 : (∑ p : Fin n × Fin n, if p.2 < p.1 then pairExt 1 f p.1 p.2 else 0) = ∑ p : PairIdx n, f p := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      have h1 := congrArg Subtype.val h
      exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
    · intro q _; exact ⟨(q.1.2, q.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
    · intro p hp; rw [pairExt_gt 1 f (Finset.mem_filter.mp hp).2, one_mul]
  rw [h1, h2]; ring

lemma sum_vertexSum_minus {n : ℕ} (f : PairVec n) :
    ∑ i : Fin n, vertexSum (-1) f i = 0 := by
  unfold vertexSum
  have hneg : (∑ i : Fin n, ∑ j : Fin n, pairExt (-1) f i j) =
      -(∑ i : Fin n, ∑ j : Fin n, pairExt (-1) f i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := pairExt_swap (by norm_num : (-1 : ℝ) * (-1) = 1) f j i
    linarith
  linarith

/-- Membership in `U ⊂ V^+` (zero vertex sums). -/
def isInU {n : ℕ} (f : PairVec n) : Prop :=
  ∀ i : Fin n, vertexSum 1 f i = 0

/-- Membership in `W ⊂ V^-` (zero vertex sums / orthogonal to gradients). -/
def isInW {n : ℕ} (f : PairVec n) : Prop :=
  ∀ i : Fin n, vertexSum (-1) f i = 0

/-- Orthogonal projector `P : V^+ → U` (for `n ≥ 3`). -/
noncomputable def projU (n : ℕ) : PairVec n →ₗ[ℝ] PairVec n where
  toFun f p :=
    f p - (vertexSum 1 f p.1.1 + vertexSum 1 f p.1.2) / ((n : ℝ) - 2) +
      (2 * ∑ q : PairIdx n, f q) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
  map_add' f g := by
    funext p
    simp only [Pi.add_apply, vertexSum_add, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, vertexSum_smul, ← Finset.mul_sum, RingHom.id_apply]
    ring

/-- Orthogonal projector `P_- : V^- → W` (for `n ≥ 1`). -/
noncomputable def projW (n : ℕ) : PairVec n →ₗ[ℝ] PairVec n where
  toFun f p :=
    f p - (vertexSum (-1) f p.1.1 - vertexSum (-1) f p.1.2) / (n : ℝ)
  map_add' f g := by
    funext p
    simp only [Pi.add_apply, vertexSum_add]
    ring
  map_smul' c f := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, vertexSum_smul, RingHom.id_apply]
    ring

lemma pairExt_projU {n : ℕ} (f : PairVec n) {i j : Fin n} (hij : i ≠ j) :
    pairExt 1 (projU n f) i j =
      pairExt 1 f i j - (vertexSum 1 f i + vertexSum 1 f j) / ((n : ℝ) - 2) +
        (2 * ∑ q : PairIdx n, f q) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [pairExt_lt 1 _ hlt, pairExt_lt 1 _ hlt]; rfl
  · rw [pairExt_gt 1 _ hgt, pairExt_gt 1 _ hgt, one_mul, one_mul]
    simp only [projU, LinearMap.coe_mk, AddHom.coe_mk]
    ring

lemma pairExt_projW {n : ℕ} (f : PairVec n) (i j : Fin n) :
    pairExt (-1) (projW n f) i j =
      pairExt (-1) f i j - (vertexSum (-1) f i - vertexSum (-1) f j) / (n : ℝ) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [pairExt_lt (-1) _ hlt, pairExt_lt (-1) _ hlt]; rfl
  · simp [pairExt_self]
  · rw [pairExt_gt (-1) _ hgt, pairExt_gt (-1) _ hgt]
    simp only [projW, LinearMap.coe_mk, AddHom.coe_mk]
    ring

lemma projU_mem_U {n : ℕ} (hn : 3 ≤ n) (f : PairVec n) : isInU (projU n f) := by
  intro i
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  unfold vertexSum
  have hsplit : ∀ j : Fin n,
      pairExt 1 (projU n f) i j =
      if j ≠ i then
        pairExt 1 f i j - (vertexSum 1 f i + vertexSum 1 f j) / ((n : ℝ) - 2) +
          (2 * ∑ q : PairIdx n, f q) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
      else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [pairExt_self]
    · rw [ite_eq_left hji, pairExt_projU f (Ne.symm hji)]
  simp_rw [hsplit]
  rw [← Finset.sum_filter (p := fun j => j ≠ i)]
  have h1 : (Finset.univ.filter (fun j : Fin n => j ≠ i)) = Finset.univ.erase i := by
    ext j; simp
  rw [h1]
  -- Evaluate each of the three sums over univ.erase i!
  have hsum_f : ∑ j ∈ Finset.univ.erase i, pairExt 1 f i j = vertexSum 1 f i := by
    unfold vertexSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pairExt_self, zero_add]
  have hsum_v : ∑ j ∈ Finset.univ.erase i, vertexSum 1 f j =
      2 * (∑ q : PairIdx n, f q) - vertexSum 1 f i := by
    have h := sum_vertexSum_plus f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    linarith
  have hcard : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 1 ≤ n := by omega
    rw [Nat.cast_sub this]; simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, nsmul_eq_mul, hsum_f, hsum_v, hcard]
  field_simp
  ring

lemma projW_mem_W {n : ℕ} (hn : 1 ≤ n) (f : PairVec n) : isInW (projW n f) := by
  intro i
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold vertexSum
  simp_rw [pairExt_projW]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_vertexSum_minus]
  change vertexSum (-1) f i - ((n : ℝ) * vertexSum (-1) f i - 0) / (n : ℝ) = 0
  field_simp
  ring

lemma projU_eq_self_of_mem_U {n : ℕ} {f : PairVec n} (hf : isInU f) :
    projU n f = f := by
  have htot : 2 * ∑ q : PairIdx n, f q = 0 := by
    rw [← sum_vertexSum_plus]
    exact Finset.sum_eq_zero fun i _ => hf i
  funext p
  simp only [projU, LinearMap.coe_mk, AddHom.coe_mk, hf p.1.1, hf p.1.2, htot,
    add_zero, zero_div, sub_zero]

lemma projW_eq_self_of_mem_W {n : ℕ} {f : PairVec n} (hf : isInW f) :
    projW n f = f := by
  funext p
  simp only [projW, LinearMap.coe_mk, AddHom.coe_mk, hf p.1.1, hf p.1.2,
    sub_self, zero_div, sub_zero]

lemma projU_idempotent {n : ℕ} (hn : 3 ≤ n) (f : PairVec n) :
    projU n (projU n f) = projU n f :=
  projU_eq_self_of_mem_U (projU_mem_U hn f)

lemma projW_idempotent {n : ℕ} (hn : 1 ≤ n) (f : PairVec n) :
    projW n (projW n f) = projW n f :=
  projW_eq_self_of_mem_W (projW_mem_W hn f)

lemma pairDot_additive_eq_zero_of_mem_U {n : ℕ} (b : Fin n → ℝ) {u : PairVec n} (hu : isInU u) :
    pairDot (fun p : PairIdx n => b p.1.1 + b p.1.2) u = 0 := by
  have hdouble : 2 * pairDot (fun p : PairIdx n => b p.1.1 + b p.1.2) u =
      ∑ i : Fin n, ∑ j : Fin n, (b i + b j) * pairExt 1 u i j := by
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, (b i + b j) * pairExt 1 u i j) =
        (∑ p : Fin n × Fin n, if p.1 < p.2 then (b p.1 + b p.2) * pairExt 1 u p.1 p.2 else 0) +
        (∑ p : Fin n × Fin n, if p.2 < p.1 then (b p.1 + b p.2) * pairExt 1 u p.1 p.2 else 0) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [heq, pairExt_self]
      · simp [hgt, not_lt_of_gt hgt]
    rw [hsplit]
    have h1 : (∑ p : Fin n × Fin n, if p.1 < p.2 then (b p.1 + b p.2) * pairExt 1 u p.1 p.2 else 0) =
        pairDot (fun p : PairIdx n => b p.1.1 + b p.1.2) u := by
      rw [← Finset.sum_filter]; unfold pairDot
      refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro q _; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro p hp; rw [pairExt_lt 1 u (Finset.mem_filter.mp hp).2]
    have h2 : (∑ p : Fin n × Fin n, if p.2 < p.1 then (b p.1 + b p.2) * pairExt 1 u p.1 p.2 else 0) =
        pairDot (fun p : PairIdx n => b p.1.1 + b p.1.2) u := by
      rw [← Finset.sum_filter]; unfold pairDot
      refine Finset.sum_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ h
        have h1 := congrArg Subtype.val h
        exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
      · intro q _; exact ⟨(q.1.2, q.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro p hp; rw [pairExt_gt 1 u (Finset.mem_filter.mp hp).2, one_mul, add_comm]
    rw [h1, h2]; ring
  have hzero : ∑ i : Fin n, ∑ j : Fin n, (b i + b j) * pairExt 1 u i j = 0 := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hL : ∑ i : Fin n, ∑ j : Fin n, b i * pairExt 1 u i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum]; change b i * vertexSum 1 u i = 0; rw [hu i, mul_zero]
    have hR : ∑ i : Fin n, ∑ j : Fin n, b j * pairExt 1 u i j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]
      have hsym : ∑ i : Fin n, pairExt 1 u i j = vertexSum 1 u j := by
        unfold vertexSum
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := pairExt_swap (by norm_num : (1 : ℝ) * 1 = 1) u j i
        linarith
      rw [hsym, hu j, mul_zero]
    rw [hL, hR, add_zero]
  linarith

lemma pairDot_gradient_eq_zero_of_mem_W {n : ℕ} (b : Fin n → ℝ) {u : PairVec n} (hu : isInW u) :
    pairDot (fun p : PairIdx n => b p.1.1 - b p.1.2) u = 0 := by
  have hdouble : 2 * pairDot (fun p : PairIdx n => b p.1.1 - b p.1.2) u =
      ∑ i : Fin n, ∑ j : Fin n, (b i - b j) * pairExt (-1) u i j := by
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, (b i - b j) * pairExt (-1) u i j) =
        (∑ p : Fin n × Fin n, if p.1 < p.2 then (b p.1 - b p.2) * pairExt (-1) u p.1 p.2 else 0) +
        (∑ p : Fin n × Fin n, if p.2 < p.1 then (b p.1 - b p.2) * pairExt (-1) u p.1 p.2 else 0) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [heq, pairExt_self]
      · simp [hgt, not_lt_of_gt hgt]
    rw [hsplit]
    have h1 : (∑ p : Fin n × Fin n, if p.1 < p.2 then (b p.1 - b p.2) * pairExt (-1) u p.1 p.2 else 0) =
        pairDot (fun p : PairIdx n => b p.1.1 - b p.1.2) u := by
      rw [← Finset.sum_filter]; unfold pairDot
      refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro q _; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro p hp; rw [pairExt_lt (-1) u (Finset.mem_filter.mp hp).2]
    have h2 : (∑ p : Fin n × Fin n, if p.2 < p.1 then (b p.1 - b p.2) * pairExt (-1) u p.1 p.2 else 0) =
        pairDot (fun p : PairIdx n => b p.1.1 - b p.1.2) u := by
      rw [← Finset.sum_filter]; unfold pairDot
      refine Finset.sum_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ h
        have h1 := congrArg Subtype.val h
        exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
      · intro q _; exact ⟨(q.1.2, q.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro p hp; rw [pairExt_gt (-1) u (Finset.mem_filter.mp hp).2]; ring
    rw [h1, h2]; ring
  have hzero : ∑ i : Fin n, ∑ j : Fin n, (b i - b j) * pairExt (-1) u i j = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hL : ∑ i : Fin n, ∑ j : Fin n, b i * pairExt (-1) u i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum]; change b i * vertexSum (-1) u i = 0; rw [hu i, mul_zero]
    have hR : ∑ i : Fin n, ∑ j : Fin n, b j * pairExt (-1) u i j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]
      have hskew : ∑ i : Fin n, pairExt (-1) u i j = -vertexSum (-1) u j := by
        unfold vertexSum
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := pairExt_swap (by norm_num : (-1 : ℝ) * (-1) = 1) u j i
        linarith
      rw [hskew, hu j, neg_zero, mul_zero]
    rw [hL, hR, sub_self]
  linarith

lemma pairDot_projU_left {n : ℕ} (hn : 3 ≤ n) (f g : PairVec n) :
    pairDot (projU n f) g = pairDot f (projU n g) := by
  have hdiff_left : pairDot (f - projU n f) (projU n g) = 0 := by
    let b : Fin n → ℝ := fun i =>
      vertexSum 1 f i / ((n : ℝ) - 2) -
        (∑ q : PairIdx n, f q) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
    have hEq : f - projU n f = fun p : PairIdx n => b p.1.1 + b p.1.2 := by
      funext p
      simp only [Pi.sub_apply, projU, LinearMap.coe_mk, AddHom.coe_mk, b]
      ring
    rw [hEq]
    exact pairDot_additive_eq_zero_of_mem_U b (projU_mem_U hn g)
  have hdiff_right : pairDot (projU n f) (g - projU n g) = 0 := by
    rw [pairDot_comm]
    let b : Fin n → ℝ := fun i =>
      vertexSum 1 g i / ((n : ℝ) - 2) -
        (∑ q : PairIdx n, g q) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
    have hEq : g - projU n g = fun p : PairIdx n => b p.1.1 + b p.1.2 := by
      funext p
      simp only [Pi.sub_apply, projU, LinearMap.coe_mk, AddHom.coe_mk, b]
      ring
    rw [hEq]
    exact pairDot_additive_eq_zero_of_mem_U b (projU_mem_U hn f)
  rw [pairDot_sub_left] at hdiff_left
  rw [pairDot_sub_right] at hdiff_right
  linarith

lemma pairDot_projW_left {n : ℕ} (hn : 1 ≤ n) (f g : PairVec n) :
    pairDot (projW n f) g = pairDot f (projW n g) := by
  have hdiff_left : pairDot (f - projW n f) (projW n g) = 0 := by
    let b : Fin n → ℝ := fun i => vertexSum (-1) f i / (n : ℝ)
    have hEq : f - projW n f = fun p : PairIdx n => b p.1.1 - b p.1.2 := by
      funext p
      simp only [Pi.sub_apply, projW, LinearMap.coe_mk, AddHom.coe_mk, b]
      ring
    rw [hEq]
    exact pairDot_gradient_eq_zero_of_mem_W b (projW_mem_W hn g)
  have hdiff_right : pairDot (projW n f) (g - projW n g) = 0 := by
    rw [pairDot_comm]
    let b : Fin n → ℝ := fun i => vertexSum (-1) g i / (n : ℝ)
    have hEq : g - projW n g = fun p : PairIdx n => b p.1.1 - b p.1.2 := by
      funext p
      simp only [Pi.sub_apply, projW, LinearMap.coe_mk, AddHom.coe_mk, b]
      ring
    rw [hEq]
    exact pairDot_gradient_eq_zero_of_mem_W b (projW_mem_W hn f)
  rw [pairDot_sub_left] at hdiff_left
  rw [pairDot_sub_right] at hdiff_right
  linarith

lemma projU_eq_zero_of_additive {n : ℕ} (hn : 3 ≤ n) (b : Fin n → ℝ) :
    projU n (fun p : PairIdx n => b p.1.1 + b p.1.2) = 0 := by
  rw [← pairDot_self_eq_zero_iff]
  rw [pairDot_projU_left hn, projU_idempotent hn]
  exact pairDot_additive_eq_zero_of_mem_U b (projU_mem_U hn _)

lemma projW_eq_zero_of_gradient {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) :
    projW n (fun p : PairIdx n => b p.1.1 - b p.1.2) = 0 := by
  rw [← pairDot_self_eq_zero_iff]
  rw [pairDot_projW_left hn, projW_idempotent hn]
  exact pairDot_gradient_eq_zero_of_mem_W b (projW_mem_W hn _)

lemma projU_comm_rhoPair {n : ℕ} (_hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) (f : PairVec n) :
    projU n (rhoPair n 1 (by norm_num) w f) = rhoPair n 1 (by norm_num) w (projU n f) := by
  have htot : ∑ q : PairIdx n, rhoPair n 1 (by norm_num) w f q = ∑ q : PairIdx n, f q := by
    have h1 := sum_vertexSum_plus (rhoPair n 1 (by norm_num) w f)
    have h2 := sum_vertexSum_plus f
    simp_rw [vertexSum_rhoPair] at h1
    rw [Fintype.sum_equiv w⁻¹ _ _ (fun _ => rfl)] at h1
    linarith
  funext p
  have hne : w⁻¹ p.1.1 ≠ w⁻¹ p.1.2 := fun h => (ne_of_lt p.2) (w⁻¹.injective h)
  change (rhoPair n 1 (by norm_num) w f) p -
    (vertexSum 1 (rhoPair n 1 (by norm_num) w f) p.1.1 +
      vertexSum 1 (rhoPair n 1 (by norm_num) w f) p.1.2) / ((n : ℝ) - 2) +
    (2 * ∑ q : PairIdx n, rhoPair n 1 (by norm_num) w f q) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) =
    pairExt 1 (projU n f) (w⁻¹ p.1.1) (w⁻¹ p.1.2)
  rw [pairExt_projU f hne, vertexSum_rhoPair, vertexSum_rhoPair, htot]
  rfl

lemma projW_comm_rhoPair {n : ℕ} (w : Equiv.Perm (Fin n)) (f : PairVec n) :
    projW n (rhoPair n (-1) (by norm_num) w f) = rhoPair n (-1) (by norm_num) w (projW n f) := by
  funext p
  change (rhoPair n (-1) (by norm_num) w f) p -
    (vertexSum (-1) (rhoPair n (-1) (by norm_num) w f) p.1.1 -
      vertexSum (-1) (rhoPair n (-1) (by norm_num) w f) p.1.2) / (n : ℝ) =
    pairExt (-1) (projW n f) (w⁻¹ p.1.1) (w⁻¹ p.1.2)
  rw [pairExt_projW f, vertexSum_rhoPair, vertexSum_rhoPair]
  rfl

lemma rhoPair_preserves_U {n : ℕ} (w : Equiv.Perm (Fin n)) {f : PairVec n} (hf : isInU f) :
    isInU (rhoPair n 1 (by norm_num) w f) := by
  intro i; rw [vertexSum_rhoPair, hf]

lemma rhoPair_preserves_W {n : ℕ} (w : Equiv.Perm (Fin n)) {f : PairVec n} (hf : isInW f) :
    isInW (rhoPair n (-1) (by norm_num) w f) := by
  intro i; rw [vertexSum_rhoPair, hf]

lemma projU_comm_evalRep {n : ℕ} (hn : 3 ≤ n) (x : MonoidAlgebra ℝ (Equiv.Perm (Fin n)))
    (f : PairVec n) :
    projU n (evalRep (rhoPair n 1 (by norm_num)) x f) =
      evalRep (rhoPair n 1 (by norm_num)) x (projU n f) := by
  simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [projU_comm_rhoPair hn]

lemma projW_comm_evalRep {n : ℕ} (x : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) (f : PairVec n) :
    projW n (evalRep (rhoPair n (-1) (by norm_num)) x f) =
      evalRep (rhoPair n (-1) (by norm_num)) x (projW n f) := by
  simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [projW_comm_rhoPair]

/-! ### Canonical Vectors `dVec`, `wVec`, `fVec`, `gVec` -/

/-- `d_{i, j} = j - i` on `V^+`. -/
def dVec (n : ℕ) : PairVec n := fun p => (p.1.2.val : ℝ) - (p.1.1.val : ℝ)

/-- `w = P d ∈ U`. -/
noncomputable def wVec (n : ℕ) : PairVec n := projU n (dVec n)

/-- `f_{i, j} = 1` on `V^-`. -/
def fVec (n : ℕ) : PairVec n := fun _ => 1

/-- `g = P_- f ∈ W`. -/
noncomputable def gVec (n : ℕ) : PairVec n := projW n (fVec n)

/-- Explicit formula `g_{i, j} = 1 - 2(j - i) / n` (`eq:g-coords` in `paper.tex`). -/
lemma gVec_apply {n : ℕ} (_hn : 1 ≤ n) (p : PairIdx n) :
    gVec n p = 1 - 2 * ((p.1.2.val : ℝ) - (p.1.1.val : ℝ)) / (n : ℝ) := by
  have hv : ∀ i : Fin n, vertexSum (-1) (fVec n) i = (n : ℝ) - 1 - 2 * (i.val : ℝ) := by
    intro i
    unfold vertexSum
    have hsplit : (∑ j : Fin n, pairExt (-1) (fVec n) i j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (1 : ℝ)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), (-1 : ℝ)) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hlt | heq | hgt
      · simp [pairExt_lt (-1) (fVec n) hlt, fVec, hlt, not_lt_of_gt hlt]
      · simp [heq, pairExt_self]
      · simp [pairExt_gt (-1) (fVec n) hgt, fVec, hgt, not_lt_of_gt hgt]
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one]
    have hlt_card : (Finset.univ.filter (fun j : Fin n => j < i)).card = i.val := by
      have hEq : Finset.univ.filter (fun j : Fin n => j < i) = Finset.Iio i := by ext j; simp
      rw [hEq, Fin.card_Iio]
    have hgt_card : (Finset.univ.filter (fun j : Fin n => i < j)).card = n - 1 - i.val := by
      have hEq : Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by ext j; simp
      rw [hEq, Fin.card_Ioi]
    rw [hlt_card, hgt_card]
    have hi : i.val + 1 ≤ n := i.isLt
    have hcast : ((n - 1 - i.val : ℕ) : ℝ) = (n : ℝ) - 1 - (i.val : ℝ) := by
      have h1 : 1 + i.val ≤ n := by omega
      have h2 : n - 1 - i.val = n - (1 + i.val) := by omega
      rw [h2, Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcast]
    ring
  simp only [gVec, projW, LinearMap.coe_mk, AddHom.coe_mk, fVec, hv]
  ring

lemma gVec_ne_zero {n : ℕ} (hn : 3 ≤ n) : gVec n ≠ 0 := by
  intro h
  have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp
  have hv := congrFun h ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), h01⟩
  rw [gVec_apply (by omega)] at hv
  simp only [Pi.zero_apply, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at hv
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  field_simp at hv
  linarith

/-- Explicit squared norm `‖g‖^2 = (n - 1)(n - 2) / 6` (used in Proposition 6). -/
lemma pairDot_gVec_self {n : ℕ} (hn : 1 ≤ n) :
    pairDot (gVec n) (gVec n) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  -- Use ⟨P_- f, P_- f⟩ = ⟨f, f⟩ - (1/n) ∑ r_i(f)^2!
  -- Wait: directly evaluate ∑_{i < j} (1 - 2(j - i)/n)^2 by induction on n, or via projW!
  -- Via projW: ⟨g, g⟩ = ⟨projW f, f⟩ = ∑_{i < j} (1 - 2(j - i)/n)!
  have hdot : pairDot (gVec n) (gVec n) = pairDot (gVec n) (fVec n) := by
    conv_lhs => rw [gVec, pairDot_projW_left hn, projW_idempotent hn]
    rw [← pairDot_projW_left hn]
    rfl
  rw [hdot]
  unfold pairDot
  simp_rw [gVec_apply hn, fVec, mul_one]
  -- Evaluate ∑_{0 ≤ i < j < n} (1 - 2(j - i)/n) = C(n, 2) - (2/n) * C(n + 1, 3)!
  -- Prove by simple induction on n!
  have hsum_pair : ∀ m : ℕ,
      (∑ p : PairIdx m, (1 : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 ∧
      (∑ p : PairIdx m, ((p.1.2.val : ℝ) - (p.1.1.val : ℝ))) =
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 1) / 6 := by
    intro m
    induction m with
    | zero =>
      simp
    | succ k ih =>
      -- Partition PairIdx (k + 1) into p.1.2 < last k (bijecting with PairIdx k) and p.1.2 = last k (bijecting with Fin k)!
      have hsplit : ∀ (F : PairIdx (k + 1) → ℝ),
          (∑ p : PairIdx (k + 1), F p) =
          (∑ q : PairIdx k, F ⟨(q.1.1.castSucc, q.1.2.castSucc),
            Fin.castSucc_lt_castSucc_iff.mpr q.2⟩) +
          (∑ i : Fin k, F ⟨(i.castSucc, Fin.last k), Fin.castSucc_lt_last i⟩) := by
        intro F
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun p : PairIdx (k + 1) => p.1.2 ≠ Fin.last k)]
        congr 1
        · refine Finset.sum_bij (fun p hp =>
              have h2 : p.1.2.val < k := by
                have hne : p.1.2 ≠ Fin.last k := (Finset.mem_filter.mp hp).2
                have hlt := p.1.2.isLt
                have hval : p.1.2.val ≠ k := fun h => hne (Fin.ext h)
                omega
              have h1 : p.1.1.val < k := lt_trans p.2 h2
              ⟨(⟨p.1.1.val, h1⟩, ⟨p.1.2.val, h2⟩), p.2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ _ p₂ _ h
            apply Subtype.ext
            have h' := congrArg Subtype.val h
            exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) h'))
              (Fin.ext (congrArg (fun x => x.2.val) h'))
          · intro q _
            exact ⟨⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_ne_last q.1.2⟩, rfl⟩
          · intro p _; congr 1
        · refine Finset.sum_bij (fun p hp =>
              have h2 : p.1.2 = Fin.last k := not_not.mp (Finset.mem_filter.mp hp).2
              have h1 : p.1.1.val < k := by
                have := p.2; rw [h2] at this; exact this
              ⟨p.1.1.val, h1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            have h2₁ : p₁.1.2 = Fin.last k := not_not.mp (Finset.mem_filter.mp hp₁).2
            have h2₂ : p₂.1.2 = Fin.last k := not_not.mp (Finset.mem_filter.mp hp₂).2
            apply Subtype.ext
            exact Prod.ext (Fin.ext (Fin.mk.inj h)) (h2₁.trans h2₂.symm)
          · intro i _
            exact ⟨⟨(i.castSucc, Fin.last k), Fin.castSucc_lt_last i⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr rfl⟩, rfl⟩
          · intro p hp
            have h2 : p.1.2 = Fin.last k := not_not.mp (Finset.mem_filter.mp hp).2
            congr 1
            apply Subtype.ext
            exact Prod.ext (Fin.ext rfl) h2
      have hsum_i : ∑ i : Fin k, (i.val : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        have h1 : (∑ i : Fin k, i.val) * 2 = k * (k - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun x => x)]
          have := Finset.sum_range_id_mul_two k
          linarith
        have hcast := congrArg (Nat.cast (R := ℝ)) h1
        push_cast at hcast
        cases k with
        | zero => simp
        | succ r =>
          push_cast at hcast ⊢
          linarith
      constructor
      · rw [hsplit (fun _ => (1 : ℝ)), ih.1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_add, Nat.cast_one]
        ring
      · rw [hsplit (fun p => (p.1.2.val : ℝ) - (p.1.1.val : ℝ))]
        simp only [Fin.val_castSucc, Fin.val_last, ih.2, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_i,
          Nat.cast_add, Nat.cast_one]
        ring
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    (hsum_pair n).1, (hsum_pair n).2]
  field_simp
  ring

/-- The 4-edge contrast `h = e_{03} + e_{12} - e_{02} - e_{13} ∈ U` (for `n ≥ 4`). -/
def h4Vec (n : ℕ) (hn : 4 ≤ n) : PairVec n :=
  pairBasis ⟨(⟨0, by omega⟩, ⟨3, by omega⟩), by simp⟩ +
  pairBasis ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp⟩ -
  pairBasis ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp⟩ -
  pairBasis ⟨(⟨1, by omega⟩, ⟨3, by omega⟩), by simp⟩

lemma h4Vec_mem_U {n : ℕ} (hn : 4 ≤ n) : isInU (h4Vec n hn) := by
  intro i
  -- Compute vertexSum 1 (pairBasis p) i = if i = p.1 ∨ i = p.2 then 1 else 0
  have hvs_basis : ∀ (p : PairIdx n) (k : Fin n),
      vertexSum 1 (pairBasis p) k = (if k = p.1.1 then 1 else 0) + (if k = p.1.2 then 1 else 0) := by
    intro p k
    unfold vertexSum
    have h1 : ∀ j : Fin n, pairExt 1 (pairBasis p) k j =
        if (k = p.1.1 ∧ j = p.1.2) ∨ (k = p.1.2 ∧ j = p.1.1) then 1 else 0 := by
      intro j
      rcases lt_trichotomy k j with hlt | rfl | hgt
      · rw [pairExt_lt 1 _ hlt]
        unfold pairBasis
        have hne : ¬ (k = p.1.2 ∧ j = p.1.1) := by
          rintro ⟨rfl, rfl⟩; exact not_lt_of_gt p.2 hlt
        simp only [Subtype.ext_iff, Prod.ext_iff, hne, or_false]
      · rw [pairExt_self]
        have hne1 : ¬ (k = p.1.1 ∧ k = p.1.2) := by rintro ⟨h1, h2⟩; exact (ne_of_lt p.2) (h1.symm.trans h2)
        have hne2 : ¬ (k = p.1.2 ∧ k = p.1.1) := by rintro ⟨h1, h2⟩; exact (ne_of_lt p.2) (h2.symm.trans h1)
        simp [hne1, hne2]
      · rw [pairExt_gt 1 _ hgt, one_mul]
        unfold pairBasis
        have hne : ¬ (k = p.1.1 ∧ j = p.1.2) := by
          rintro ⟨rfl, rfl⟩; exact not_lt_of_gt p.2 hgt
        simp only [Subtype.ext_iff, Prod.ext_iff, hne, false_or, and_comm]
    simp_rw [h1]
    by_cases hk1 : k = p.1.1
    · subst hk1
      have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      simp only [ite_true, hne, ite_false, add_zero, true_and, false_and, or_false]
      rw [Finset.sum_eq_single p.1.2]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hk2 : k = p.1.2
      · subst hk2
        simp only [hk1, ite_false, ite_true, zero_add, false_and, true_and, false_or]
        rw [Finset.sum_eq_single p.1.1]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hk1, hk2]
  have hsub : ∀ f g : PairVec n, vertexSum 1 (f - g) i = vertexSum 1 f i - vertexSum 1 g i := by
    intro f g
    have h1 := vertexSum_add 1 (f - g) g i
    rw [sub_add_cancel] at h1
    linarith
  unfold h4Vec
  rw [hsub, hsub, vertexSum_add, hvs_basis, hvs_basis, hvs_basis, hvs_basis]
  ring

lemma wVec_ne_zero {n : ℕ} (hn : 4 ≤ n) : wVec n ≠ 0 := by
  intro hw0
  -- Pair wVec with e_{01} + e_{23} - e_{02} - e_{13} ∈ U (gives -2 ≠ 0)!
  let c : PairVec n :=
    pairBasis ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ +
    pairBasis ⟨(⟨2, by omega⟩, ⟨3, by omega⟩), by simp⟩ -
    pairBasis ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp⟩ -
    pairBasis ⟨(⟨1, by omega⟩, ⟨3, by omega⟩), by simp⟩
  have hcU : isInU c := by
    intro i
    have hvs_basis : ∀ (p : PairIdx n) (k : Fin n),
        vertexSum 1 (pairBasis p) k = (if k = p.1.1 then 1 else 0) + (if k = p.1.2 then 1 else 0) := by
      intro p k
      unfold vertexSum
      have h1 : ∀ j : Fin n, pairExt 1 (pairBasis p) k j =
          if (k = p.1.1 ∧ j = p.1.2) ∨ (k = p.1.2 ∧ j = p.1.1) then 1 else 0 := by
        intro j
        rcases lt_trichotomy k j with hlt | rfl | hgt
        · rw [pairExt_lt 1 _ hlt]; unfold pairBasis
          have hne : ¬ (k = p.1.2 ∧ j = p.1.1) := by rintro ⟨rfl, rfl⟩; exact not_lt_of_gt p.2 hlt
          simp only [Subtype.ext_iff, Prod.ext_iff, hne, or_false]
        · rw [pairExt_self]
          have hne1 : ¬ (k = p.1.1 ∧ k = p.1.2) := by rintro ⟨h1, h2⟩; exact (ne_of_lt p.2) (h1.symm.trans h2)
          have hne2 : ¬ (k = p.1.2 ∧ k = p.1.1) := by rintro ⟨h1, h2⟩; exact (ne_of_lt p.2) (h2.symm.trans h1)
          simp [hne1, hne2]
        · rw [pairExt_gt 1 _ hgt, one_mul]; unfold pairBasis
          have hne : ¬ (k = p.1.1 ∧ j = p.1.2) := by rintro ⟨rfl, rfl⟩; exact not_lt_of_gt p.2 hgt
          simp only [Subtype.ext_iff, Prod.ext_iff, hne, false_or, and_comm]
      simp_rw [h1]
      by_cases hk1 : k = p.1.1
      · subst hk1; have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
        simp only [ite_true, hne, ite_false, add_zero, true_and, false_and, or_false]
        rw [Finset.sum_eq_single p.1.2]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hk2 : k = p.1.2
        · subst hk2
          simp only [hk1, ite_false, ite_true, zero_add, false_and, true_and, false_or]
          rw [Finset.sum_eq_single p.1.1]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hk1, hk2]
    have hsub : ∀ f g : PairVec n, vertexSum 1 (f - g) i = vertexSum 1 f i - vertexSum 1 g i := by
      intro f g; have h1 := vertexSum_add 1 (f - g) g i; rw [sub_add_cancel] at h1; linarith
    dsimp only [c]
    rw [hsub, hsub, vertexSum_add, hvs_basis, hvs_basis, hvs_basis, hvs_basis]
    ring
  have hval : pairDot c (wVec n) = -2 := by
    rw [wVec, ← pairDot_projU_left (by omega), projU_eq_self_of_mem_U hcU]
    dsimp only [c]
    simp only [pairDot_sub_left, pairDot_add_left, pairDot_pairBasis_left, dVec]
    norm_num
  rw [hw0] at hval
  simp [pairDot] at hval

end RSWShuffling
