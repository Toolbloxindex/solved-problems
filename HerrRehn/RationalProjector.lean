module

public import HerrRehn.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace HerrRehn

open scoped BigOperators Matrix

section RationalOrthogonalProjector

variable {n : ℕ}

theorem dotQ_comm (u v : Fin n → ℚ) : dotQ u v = dotQ v u := by
  simp only [dotQ, mul_comm]

theorem dotQ_add_left (u v w : Fin n → ℚ) : dotQ (u + v) w = dotQ u w + dotQ v w := by
  simp only [dotQ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotQ_sub_left (u v w : Fin n → ℚ) : dotQ (u - v) w = dotQ u w - dotQ v w := by
  simp only [dotQ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dotQ_smul_left (c : ℚ) (u v : Fin n → ℚ) : dotQ (c • u) v = c * dotQ u v := by
  simp only [dotQ, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dotQ_self_eq_zero_iff (u : Fin n → ℚ) : dotQ u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℚ) ≤ u j * u j :=
      fun j _ => mul_self_nonneg (u j)
    have hi : u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp [dotQ]

theorem dotQ_mulVec_transpose {m : ℕ} (M : Matrix (Fin n) (Fin m) ℚ) (u : Fin m → ℚ)
    (v : Fin n → ℚ) :
    dotQ (M.mulVec u) v = ∑ j : Fin m, u j * (Mᵀ.mulVec v j) := by
  simp only [dotQ, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  trans ∑ i : Fin n, ∑ j : Fin m, M i j * u j * v i
  · exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem dotQ_mulVec_transpose_sq (M : Matrix (Fin n) (Fin n) ℚ) (u v : Fin n → ℚ) :
    dotQ (M.mulVec u) v = dotQ u (Mᵀ.mulVec v) :=
  dotQ_mulVec_transpose M u v

/-- Column matrix whose columns are a chosen `ℚ`-basis of `VQ`. -/
noncomputable def basisColMat (VQ : Submodule ℚ (Fin n → ℚ)) :
    Matrix (Fin n) (Fin (Module.finrank ℚ VQ)) ℚ :=
  Matrix.of fun i j => (Module.finBasis ℚ VQ j : Fin n → ℚ) i

/-- Gram matrix `Dᵀ D` of the chosen `ℚ`-basis of `VQ`. -/
noncomputable def gramMat (VQ : Submodule ℚ (Fin n → ℚ)) :
    Matrix (Fin (Module.finrank ℚ VQ)) (Fin (Module.finrank ℚ VQ)) ℚ :=
  (basisColMat VQ)ᵀ * basisColMat VQ

theorem basisColMat_mulVec_eq_sum (VQ : Submodule ℚ (Fin n → ℚ))
    (x : Fin (Module.finrank ℚ VQ) → ℚ) :
    (basisColMat VQ).mulVec x = ∑ j, x j • (Module.finBasis ℚ VQ j : Fin n → ℚ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, basisColMat, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem basisColMat_mulVec_mem (VQ : Submodule ℚ (Fin n → ℚ))
    (x : Fin (Module.finrank ℚ VQ) → ℚ) :
    (basisColMat VQ).mulVec x ∈ VQ := by
  rw [basisColMat_mulVec_eq_sum]
  exact VQ.sum_mem fun j _ => VQ.smul_mem (x j) (Module.finBasis ℚ VQ j).2

theorem gramMat_transpose (VQ : Submodule ℚ (Fin n → ℚ)) :
    (gramMat VQ)ᵀ = gramMat VQ := by
  simp [gramMat, Matrix.transpose_mul]

theorem gramMat_mulVec_injective (VQ : Submodule ℚ (Fin n → ℚ)) :
    Function.Injective (gramMat VQ).mulVec := by
  intro x y hxy
  have hzero : (gramMat VQ).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hdot : dotQ ((basisColMat VQ).mulVec (x - y)) ((basisColMat VQ).mulVec (x - y)) = 0 := by
    rw [dotQ_mulVec_transpose]
    have hmul : (basisColMat VQ)ᵀ.mulVec ((basisColMat VQ).mulVec (x - y)) = 0 := by
      simpa [gramMat, Matrix.mulVec_mulVec] using hzero
    simp [hmul]
  have hDx : (basisColMat VQ).mulVec (x - y) = 0 := (dotQ_self_eq_zero_iff _).mp hdot
  rw [basisColMat_mulVec_eq_sum] at hDx
  have hsum_sub : (∑ j, (x - y) j • Module.finBasis ℚ VQ j : VQ) = 0 := by
    apply Subtype.ext
    simpa [AddSubmonoidClass.coe_finsetSum] using hDx
  have hli := (Module.finBasis ℚ VQ).linearIndependent
  have hxy0 : x - y = 0 := by
    ext j
    exact Fintype.linearIndependent_iff.mp hli (x - y) hsum_sub j
  exact sub_eq_zero.mp hxy0

theorem isUnit_gramMat_det (VQ : Submodule ℚ (Fin n → ℚ)) :
    IsUnit (gramMat VQ).det := by
  have hker : LinearMap.ker (Matrix.toLin' (gramMat VQ)) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact gramMat_mulVec_injective VQ
  have hdet0 : (gramMat VQ).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (gramMat_mulVec_injective VQ (by simpa using hMv))
  exact isUnit_iff_ne_zero.mpr hdet0

/-- Exact rational orthogonal projector matrix `D (Dᵀ D)⁻¹ Dᵀ` onto `VQ`. -/
noncomputable def ratProjMat (VQ : Submodule ℚ (Fin n → ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
  basisColMat VQ * (gramMat VQ)⁻¹ * (basisColMat VQ)ᵀ

theorem ratProjMat_transpose (VQ : Submodule ℚ (Fin n → ℚ)) :
    (ratProjMat VQ)ᵀ = ratProjMat VQ := by
  have hinvT : ((gramMat VQ)⁻¹)ᵀ = (gramMat VQ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMat_transpose]
  calc
    (ratProjMat VQ)ᵀ
        = ((basisColMat VQ)ᵀ)ᵀ * (basisColMat VQ * (gramMat VQ)⁻¹)ᵀ := by
          simp [ratProjMat, Matrix.transpose_mul]
    _ = basisColMat VQ * (((gramMat VQ)⁻¹)ᵀ * (basisColMat VQ)ᵀ) := by
          rw [Matrix.transpose_transpose, Matrix.transpose_mul]
    _ = ratProjMat VQ := by
          rw [hinvT, ← Matrix.mul_assoc, ratProjMat]

theorem ratProjMat_mul_self (VQ : Submodule ℚ (Fin n → ℚ)) :
    ratProjMat VQ * ratProjMat VQ = ratProjMat VQ := by
  have hu : IsUnit (gramMat VQ).det := isUnit_gramMat_det VQ
  let I : Matrix (Fin (Module.finrank ℚ VQ)) (Fin (Module.finrank ℚ VQ)) ℚ := 1
  calc
    ratProjMat VQ * ratProjMat VQ
        = basisColMat VQ * (gramMat VQ)⁻¹ *
            (((basisColMat VQ)ᵀ * basisColMat VQ) * (gramMat VQ)⁻¹) * (basisColMat VQ)ᵀ := by
          simp only [ratProjMat, Matrix.mul_assoc]
    _ = basisColMat VQ * (gramMat VQ)⁻¹ * (gramMat VQ * (gramMat VQ)⁻¹) * (basisColMat VQ)ᵀ := rfl
    _ = basisColMat VQ * (gramMat VQ)⁻¹ * I * (basisColMat VQ)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hu]
    _ = ratProjMat VQ := by simp [I, ratProjMat]

theorem ratProjMat_mulVec_mem (VQ : Submodule ℚ (Fin n → ℚ)) (v : Fin n → ℚ) :
    (ratProjMat VQ).mulVec v ∈ VQ := by
  have : (ratProjMat VQ).mulVec v =
      (basisColMat VQ).mulVec (((gramMat VQ)⁻¹ * (basisColMat VQ)ᵀ).mulVec v) := by
    simp [ratProjMat, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [this]
  exact basisColMat_mulVec_mem VQ _

theorem ratProjMat_mulVec_eq_self_of_mem (VQ : Submodule ℚ (Fin n → ℚ))
    {v : Fin n → ℚ} (hv : v ∈ VQ) :
    (ratProjMat VQ).mulVec v = v := by
  let b := Module.finBasis ℚ VQ
  let c : Fin (Module.finrank ℚ VQ) → ℚ := fun j => b.repr ⟨v, hv⟩ j
  have hv_eq : v = (basisColMat VQ).mulVec c := by
    rw [basisColMat_mulVec_eq_sum]
    have hrepr := b.sum_repr ⟨v, hv⟩
    have hcoe : (∑ j, c j • (b j : Fin n → ℚ)) = v := by
      have h1 : ((∑ j, c j • b j : VQ) : Fin n → ℚ) = v := congrArg Subtype.val hrepr
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      simpa using h1
    exact hcoe.symm
  rw [hv_eq]
  have hu : IsUnit (gramMat VQ).det := isUnit_gramMat_det VQ
  let I : Matrix (Fin (Module.finrank ℚ VQ)) (Fin (Module.finrank ℚ VQ)) ℚ := 1
  calc
    (ratProjMat VQ).mulVec ((basisColMat VQ).mulVec c)
        = (basisColMat VQ * ((gramMat VQ)⁻¹ * ((basisColMat VQ)ᵀ * basisColMat VQ))).mulVec c := by
          simp [ratProjMat, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (basisColMat VQ * ((gramMat VQ)⁻¹ * gramMat VQ)).mulVec c := rfl
    _ = (basisColMat VQ * I).mulVec c := by rw [Matrix.nonsing_inv_mul _ hu]
    _ = (basisColMat VQ).mulVec c := by simp [I]

theorem ratProjMat_mulVec_eq_zero_of_orth (VQ : Submodule ℚ (Fin n → ℚ))
    {v : Fin n → ℚ} (horth : ∀ u ∈ VQ, dotQ u v = 0) :
    (ratProjMat VQ).mulVec v = 0 := by
  have hDt : (basisColMat VQ)ᵀ.mulVec v = 0 := by
    ext j
    have hj : dotQ (Module.finBasis ℚ VQ j : Fin n → ℚ) v = 0 :=
      horth _ (Module.finBasis ℚ VQ j).2
    simpa [Matrix.mulVec, dotProduct, basisColMat, dotQ] using hj
  rw [ratProjMat, ← Matrix.mulVec_mulVec, hDt, Matrix.mulVec_zero]

/-- Cast a rational matrix to a real matrix. -/
def ratMatToReal {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℚ) : Matrix (Fin m) (Fin k) ℝ :=
  M.map (Rat.cast : ℚ → ℝ)

theorem ratMatToReal_mulVec {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℚ) (q : Fin k → ℚ) :
    (ratMatToReal M).mulVec (ratCastVec q) = ratCastVec (M.mulVec q) := by
  ext i
  simp [ratMatToReal, Matrix.mulVec, dotProduct, ratCastVec]

theorem ratMatToReal_mul {m k l : ℕ} (A : Matrix (Fin m) (Fin k) ℚ)
    (B : Matrix (Fin k) (Fin l) ℚ) :
    ratMatToReal (A * B) = ratMatToReal A * ratMatToReal B := by
  ext i j
  simp [ratMatToReal, Matrix.mul_apply]

theorem ratMatToReal_add {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℚ) :
    ratMatToReal (A + B) = ratMatToReal A + ratMatToReal B := by
  ext i j
  simp [ratMatToReal]

theorem ratMatToReal_transpose {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) :
    (ratMatToReal A)ᵀ = ratMatToReal Aᵀ := by
  ext i j
  simp [ratMatToReal]

theorem ratMatToReal_zero {m k : ℕ} :
    ratMatToReal (0 : Matrix (Fin m) (Fin k) ℚ) = 0 := by
  ext i j
  simp [ratMatToReal]

/-- Real orthogonal projector matrix onto `span ℝ (ratCastVec '' VQ)`. -/
noncomputable def realProjMat (VQ : Submodule ℚ (Fin n → ℚ)) : Matrix (Fin n) (Fin n) ℝ :=
  ratMatToReal (ratProjMat VQ)

theorem realProjMat_transpose (VQ : Submodule ℚ (Fin n → ℚ)) :
    (realProjMat VQ)ᵀ = realProjMat VQ := by
  rw [realProjMat, ratMatToReal_transpose, ratProjMat_transpose]

theorem realProjMat_mul_self (VQ : Submodule ℚ (Fin n → ℚ)) :
    realProjMat VQ * realProjMat VQ = realProjMat VQ := by
  rw [realProjMat, ← ratMatToReal_mul, ratProjMat_mul_self]

theorem realProjMat_mulVec_ratCastVec (VQ : Submodule ℚ (Fin n → ℚ)) (q : Fin n → ℚ) :
    (realProjMat VQ).mulVec (ratCastVec q) = ratCastVec ((ratProjMat VQ).mulVec q) :=
  ratMatToReal_mulVec (ratProjMat VQ) q

theorem realProjMat_mulVec_mem (VQ : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℝ) :
    (realProjMat VQ).mulVec x ∈ Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) := by
  have hx : x = ∑ j : Fin n, x j • stdBasisReal j := by
    ext i
    simp [stdBasisReal, Pi.single_apply]
  have hcol : ∀ j : Fin n, (realProjMat VQ).mulVec (stdBasisReal j) ∈
      Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) := by
    intro j
    have hstd : stdBasisReal j = ratCastVec (stdBasisRat j) := by
      ext i
      by_cases h : i = j
      · subst h; simp [stdBasisReal, stdBasisRat, ratCastVec]
      · simp [stdBasisReal, stdBasisRat, ratCastVec, h]
    rw [hstd, realProjMat_mulVec_ratCastVec]
    exact Submodule.subset_span ⟨(ratProjMat VQ).mulVec (stdBasisRat j),
      ratProjMat_mulVec_mem VQ (stdBasisRat j), rfl⟩
  rw [hx, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Matrix.mulVec_smul]
  exact Submodule.smul_mem _ (x j) (hcol j)

theorem realProjMat_mulVec_eq_self_of_mem (VQ : Submodule ℚ (Fin n → ℚ)) {v : Fin n → ℝ}
    (hv : v ∈ Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ)))) :
    (realProjMat VQ).mulVec v = v := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨q, hq, rfl⟩
    rw [realProjMat_mulVec_ratCastVec, ratProjMat_mulVec_eq_self_of_mem VQ hq]
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mulVec_add, hx, hy]
  · intro a x _ hx
    rw [Matrix.mulVec_smul, hx]

theorem realProjMat_mem_iff (VQ : Submodule ℚ (Fin n → ℚ)) (v : Fin n → ℝ) :
    v ∈ Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) ↔
      (realProjMat VQ).mulVec v = v := by
  constructor
  · exact realProjMat_mulVec_eq_self_of_mem VQ
  · intro h
    rw [← h]
    exact realProjMat_mulVec_mem VQ v

theorem realProjMat_mulVec_eq_zero_iff (VQ : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℝ) :
    (realProjMat VQ).mulVec x = 0 ↔
      ∀ v ∈ Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))), dot x v = 0 := by
  constructor
  · intro hx v hv
    have hPv : (realProjMat VQ).mulVec v = v := realProjMat_mulVec_eq_self_of_mem VQ hv
    rw [← hPv, ← dot_mulVec_symm (realProjMat_transpose VQ), hx]
    simp [dot]
  · intro horth
    have hns : normSq ((realProjMat VQ).mulVec x) = 0 := by
      unfold normSq
      rw [dot_mulVec_symm (realProjMat_transpose VQ), Matrix.mulVec_mulVec, realProjMat_mul_self]
      exact horth _ (realProjMat_mulVec_mem VQ x)
    exact (normSq_eq_zero_iff _).mp hns

/-- Orthogonal projector onto a `G`-invariant rational subspace commutes with `G`. -/
theorem realProjMat_comm_permAct {G : Subgroup (Equiv.Perm (Fin n))}
    (VQ : Submodule ℚ (Fin n → ℚ))
    (hinv : IsInvariantSubspace G (Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ)))))
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) (x : Fin n → ℝ) :
    (realProjMat VQ).mulVec (permAct g x) = permAct g ((realProjMat VQ).mulVec x) := by
  set P := realProjMat VQ
  set V := Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ)))
  have hx : x = P.mulVec x + (x - P.mulVec x) := by abel
  have h1 : permAct g (P.mulVec x) ∈ V := hinv g hg _ (realProjMat_mulVec_mem VQ x)
  have h2 : P.mulVec (permAct g (x - P.mulVec x)) = 0 := by
    rw [realProjMat_mulVec_eq_zero_iff]
    intro v hv
    rw [dot_permAct_left]
    have hv' : permAct g⁻¹ v ∈ V := hinv g⁻¹ (G.inv_mem hg) v hv
    have hPv' : P.mulVec (permAct g⁻¹ v) = permAct g⁻¹ v :=
      realProjMat_mulVec_eq_self_of_mem VQ hv'
    rw [dot_sub_left, ← hPv', ← dot_mulVec_symm (realProjMat_transpose VQ) (P.mulVec x),
      Matrix.mulVec_mulVec, realProjMat_mul_self, dot_mulVec_symm (realProjMat_transpose VQ),
      hPv', sub_self]
  calc
    P.mulVec (permAct g x)
        = P.mulVec (permAct g (P.mulVec x) + permAct g (x - P.mulVec x)) := by
          rw [← permAct_add, ← hx]
    _ = P.mulVec (permAct g (P.mulVec x)) + P.mulVec (permAct g (x - P.mulVec x)) :=
          Matrix.mulVec_add _ _ _
    _ = permAct g (P.mulVec x) + 0 := by
          rw [realProjMat_mulVec_eq_self_of_mem VQ h1, h2]
    _ = permAct g (P.mulVec x) := add_zero _

/-- Common positive integer denominator clearing all entries of a rational matrix. -/
theorem exists_pos_int_mul_ratMat {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ M : Matrix (Fin m) (Fin k) ℤ,
      ∀ i j, (c : ℝ) * (Q i j : ℝ) = (M i j : ℝ) := by
  let c : ℕ := ∏ p : Fin m × Fin k, (Q p.1 p.2).den
  have hc : 0 < c := Finset.prod_pos fun p _ => (Q p.1 p.2).pos
  have hdvd : ∀ i j, (Q i j).den ∣ c := fun i j =>
    Finset.dvd_prod_of_mem (fun p : Fin m × Fin k => (Q p.1 p.2).den) (Finset.mem_univ (i, j))
  let M : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun i j =>
    (Q i j).num * ((c / (Q i j).den : ℕ) : ℤ)
  refine ⟨c, hc, M, fun i j => ?_⟩
  have hmul : (c / (Q i j).den) * (Q i j).den = c := Nat.div_mul_cancel (hdvd i j)
  have hden0 : ((Q i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q i j).den_nz
  have hQ : (Q i j : ℝ) = ((Q i j).num : ℝ) / ((Q i j).den : ℝ) := Rat.cast_def (Q i j)
  rw [hQ]
  simp only [M, Matrix.of_apply, Int.cast_mul, Int.cast_natCast]
  have hmulR : ((c / (Q i j).den : ℕ) : ℝ) * ((Q i j).den : ℝ) = (c : ℝ) := by
    exact_mod_cast hmul
  rw [← hmulR]
  field_simp [hden0]

/-- Clearing denominators of a rational projector gives an integer matrix `c • P`. -/
theorem exists_pos_int_mul_realProjMat (VQ : Submodule ℚ (Fin n → ℚ)) :
    ∃ c : ℕ, 0 < c ∧ ∃ M : Matrix (Fin n) (Fin n) ℤ,
      ∀ i j, (c : ℝ) * realProjMat VQ i j = (M i j : ℝ) := by
  simpa [realProjMat, ratMatToReal] using exists_pos_int_mul_ratMat (ratProjMat VQ)

/-- Clearing denominators of a rational vector gives a positive integer multiple that is integral. -/
theorem exists_pos_int_mul_ratVec (q : Fin n → ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ w : Fin n → ℤ, (c : ℝ) • ratCastVec q = intCastVec w := by
  let Q : Matrix (Fin n) (Fin 1) ℚ := Matrix.of fun i _ => q i
  obtain ⟨c, hc, M, hM⟩ := exists_pos_int_mul_ratMat Q
  refine ⟨c, hc, fun i => M i 0, ?_⟩
  ext i
  simpa [Q, ratCastVec, intCastVec] using hM i 0

/-- Scaled projections of integer vectors by `realProjMat VQ` lie in `(1/c) ℤ^n`. -/
theorem exists_int_mul_realProjMat_mulVec (VQ : Submodule ℚ (Fin n → ℚ)) :
    ∃ c : ℕ, 0 < c ∧ ∀ z : Fin n → ℤ, ∃ w : Fin n → ℤ,
      (c : ℝ) • (realProjMat VQ).mulVec (intCastVec z) = intCastVec w := by
  obtain ⟨c, hc, M, hM⟩ := exists_pos_int_mul_realProjMat VQ
  refine ⟨c, hc, fun z => ⟨M.mulVec z, ?_⟩⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, intCastVec,
    Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← mul_assoc, hM i j]

end RationalOrthogonalProjector

section OrthogonalComplementInSumZero

variable {n : ℕ}

/-- Explicit rational projector onto `1^⊥ ⊆ ℚ^n` (for `n ≥ 1`): `I - (1/n) J`. -/
def sumZeroProjMatQ (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 1 / (n : ℚ)

theorem sumZeroProjMatQ_transpose (n : ℕ) :
    (sumZeroProjMatQ n)ᵀ = sumZeroProjMatQ n := by
  ext i j
  simp only [Matrix.transpose_apply, sumZeroProjMatQ, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

theorem sumZeroProjMatQ_mulVec (q : Fin n → ℚ) :
    (sumZeroProjMatQ n).mulVec q = q - ((∑ j : Fin n, q j) / (n : ℚ)) • onesRat n := by
  ext i
  simp only [Matrix.mulVec, dotProduct, sumZeroProjMatQ, Matrix.of_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, onesRat, mul_one, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin n, (if i = j then (1 : ℚ) else 0) * q j = q i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ j : Fin n, (1 / (n : ℚ)) * q j = (∑ j : Fin n, q j) / (n : ℚ) := by
    rw [← Finset.mul_sum]
    ring
  rw [h1, h2]

theorem sumZeroProjMatQ_mulVec_mem (hn : 0 < n) (q : Fin n → ℚ) :
    (sumZeroProjMatQ n).mulVec q ∈ sumZeroSubspaceQ n := by
  rw [sumZeroProjMatQ_mulVec]
  change ∑ i : Fin n, (q i - (∑ j : Fin n, q j) / (n : ℚ) * 1) = 0
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]
  ring

theorem sumZeroProjMatQ_mulVec_eq_self {q : Fin n → ℚ}
    (hq : q ∈ sumZeroSubspaceQ n) :
    (sumZeroProjMatQ n).mulVec q = q := by
  rw [sumZeroProjMatQ_mulVec]
  have hsum : ∑ j : Fin n, q j = 0 := hq
  rw [hsum]
  simp

theorem ratMatToReal_sumZeroProjMatQ_mulVec (x : Fin n → ℝ) :
    (ratMatToReal (sumZeroProjMatQ n)).mulVec x =
      x - ((∑ j : Fin n, x j) / (n : ℝ)) • onesReal n := by
  ext i
  simp only [ratMatToReal, Matrix.mulVec, dotProduct, sumZeroProjMatQ, Matrix.map_apply,
    Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesReal, mul_one,
    Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, sub_mul,
    Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin n, (((if i = j then (1 : ℚ) else 0) : ℚ) : ℝ) * x j = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ j : Fin n, (1 / (n : ℝ)) * x j = (∑ j : Fin n, x j) / (n : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  rw [h1, h2]

/-- Rational orthogonal complement of `VQ` inside `sumZeroSubspaceQ n`. -/
def orthComplementInSumZeroQ (VQ : Submodule ℚ (Fin n → ℚ)) : Submodule ℚ (Fin n → ℚ) where
  carrier := {w | w ∈ sumZeroSubspaceQ n ∧ ∀ v ∈ VQ, dotQ w v = 0}
  add_mem' {a b} ha hb := by
    refine ⟨(sumZeroSubspaceQ n).add_mem ha.1 hb.1, fun v hv => ?_⟩
    rw [dotQ_add_left, ha.2 v hv, hb.2 v hv, add_zero]
  zero_mem' := ⟨(sumZeroSubspaceQ n).zero_mem, fun v _ => by simp [dotQ]⟩
  smul_mem' c {x} hx := by
    refine ⟨(sumZeroSubspaceQ n).smul_mem c hx.1, fun v hv => ?_⟩
    rw [dotQ_smul_left, hx.2 v hv, mul_zero]

theorem VQ_le_sumZeroQ_of_span_le {VQ : Submodule ℚ (Fin n → ℚ)}
    (hle : Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) ≤ sumZeroSubspace n) :
    VQ ≤ sumZeroSubspaceQ n := by
  intro q hq
  have hmem : ratCastVec q ∈ sumZeroSubspace n := hle (Submodule.subset_span ⟨q, hq, rfl⟩)
  have hsumR : ∑ i : Fin n, (q i : ℝ) = 0 := hmem
  change ∑ i : Fin n, q i = 0
  exact_mod_cast hsumR

/-- Exact rational splitting identity `P_V + P_W = P_{1^⊥}`. -/
theorem ratProjMat_add_orthComplement (hn : 0 < n) {VQ : Submodule ℚ (Fin n → ℚ)}
    (hVQ : VQ ≤ sumZeroSubspaceQ n) :
    ratProjMat VQ + ratProjMat (orthComplementInSumZeroQ VQ) = sumZeroProjMatQ n := by
  set WQ := orthComplementInSumZeroQ VQ
  apply Matrix.ext_of_mulVec_single
  intro j
  set q : Fin n → ℚ := Pi.single j (1 : ℚ)
  have hsum_add : (ratProjMat VQ + ratProjMat WQ).mulVec q =
      (ratProjMat VQ).mulVec q + (ratProjMat WQ).mulVec q := Matrix.add_mulVec _ _ _
  rw [hsum_add]
  let u := (ratProjMat VQ).mulVec q
  let r := (sumZeroProjMatQ n).mulVec q - u
  have hu_mem : u ∈ VQ := ratProjMat_mulVec_mem VQ q
  have hr_mem : r ∈ WQ := by
    refine ⟨(sumZeroSubspaceQ n).sub_mem (sumZeroProjMatQ_mulVec_mem hn q) (hVQ hu_mem), ?_⟩
    intro v hv
    rw [dotQ_sub_left]
    have h1 : dotQ ((sumZeroProjMatQ n).mulVec q) v = dotQ q v := by
      rw [dotQ_mulVec_transpose_sq, sumZeroProjMatQ_transpose,
        sumZeroProjMatQ_mulVec_eq_self (hVQ hv)]
    have h2 : dotQ ((ratProjMat VQ).mulVec q) v = dotQ q v := by
      rw [dotQ_mulVec_transpose_sq, ratProjMat_transpose,
        ratProjMat_mulVec_eq_self_of_mem VQ hv]
    rw [h1, h2, sub_self]
  have hq_decomp : q = ((∑ i : Fin n, q i) / (n : ℚ)) • onesRat n + u + r := by
    have hsz := sumZeroProjMatQ_mulVec q
    simp only [r, hsz]
    abel
  have hW_ones : (ratProjMat WQ).mulVec (((∑ i : Fin n, q i) / (n : ℚ)) • onesRat n) = 0 := by
    apply ratProjMat_mulVec_eq_zero_of_orth WQ
    intro w hw
    rw [dotQ_comm, dotQ_smul_left]
    have hws : dotQ (onesRat n) w = 0 := by
      have hwsum : ∑ i : Fin n, w i = 0 := hw.1
      simpa [dotQ, onesRat] using hwsum
    rw [hws, mul_zero]
  have hW_u : (ratProjMat WQ).mulVec u = 0 := by
    apply ratProjMat_mulVec_eq_zero_of_orth WQ
    intro w hw
    exact hw.2 u hu_mem
  have hW_r : (ratProjMat WQ).mulVec r = r := ratProjMat_mulVec_eq_self_of_mem WQ hr_mem
  have hW_q : (ratProjMat WQ).mulVec q = r := by
    conv_lhs => rw [hq_decomp]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hW_ones, hW_u, hW_r, zero_add, zero_add]
  rw [hW_q]
  simp [u, r]

theorem ratProjMat_mul_orthComplement {VQ : Submodule ℚ (Fin n → ℚ)} :
    ratProjMat VQ * ratProjMat (orthComplementInSumZeroQ VQ) = 0 := by
  set WQ := orthComplementInSumZeroQ VQ
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  apply ratProjMat_mulVec_eq_zero_of_orth VQ
  intro v hv
  rw [dotQ_comm]
  exact (ratProjMat_mulVec_mem WQ (Pi.single j 1)).2 v hv

theorem orthComplement_mul_ratProjMat {VQ : Submodule ℚ (Fin n → ℚ)} :
    ratProjMat (orthComplementInSumZeroQ VQ) * ratProjMat VQ = 0 := by
  have h := congrArg Matrix.transpose (ratProjMat_mul_orthComplement (VQ := VQ))
  rw [Matrix.transpose_mul, ratProjMat_transpose, ratProjMat_transpose, Matrix.transpose_zero] at h
  exact h

/-- Real orthogonal decomposition `x = (∑ x_i / n) • 1 + P_V x + P_W x`. -/
theorem real_decomp_sumZero (hn : 0 < n) {VQ : Submodule ℚ (Fin n → ℚ)}
    (hVQ : VQ ≤ sumZeroSubspaceQ n) (x : Fin n → ℝ) :
    x = ((∑ i : Fin n, x i) / (n : ℝ)) • onesReal n +
      (realProjMat VQ).mulVec x + (realProjMat (orthComplementInSumZeroQ VQ)).mulVec x := by
  have hsum : realProjMat VQ + realProjMat (orthComplementInSumZeroQ VQ) =
      ratMatToReal (sumZeroProjMatQ n) := by
    rw [realProjMat, realProjMat, ← ratMatToReal_add, ratProjMat_add_orthComplement hn hVQ]
  have hv := congrArg (fun M => M.mulVec x) hsum
  rw [Matrix.add_mulVec, ratMatToReal_sumZeroProjMatQ_mulVec] at hv
  have : (realProjMat VQ).mulVec x + (realProjMat (orthComplementInSumZeroQ VQ)).mulVec x =
      x - ((∑ j : Fin n, x j) / (n : ℝ)) • onesReal n := hv
  ext i
  have hi := congrFun this i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

theorem realProjMat_mul_orthComplement {VQ : Submodule ℚ (Fin n → ℚ)} :
    realProjMat VQ * realProjMat (orthComplementInSumZeroQ VQ) = 0 := by
  rw [realProjMat, realProjMat, ← ratMatToReal_mul, ratProjMat_mul_orthComplement,
    ratMatToReal_zero]

theorem orthComplement_mul_realProjMat {VQ : Submodule ℚ (Fin n → ℚ)} :
    realProjMat (orthComplementInSumZeroQ VQ) * realProjMat VQ = 0 := by
  rw [realProjMat, realProjMat, ← ratMatToReal_mul, orthComplement_mul_ratProjMat,
    ratMatToReal_zero]

/-- Properties of the complementary rational subspace `W = V^⊥ ∩ 1^⊥`. -/
theorem orthComplement_properties {G : Subgroup (Equiv.Perm (Fin n))}
    {VQ : Submodule ℚ (Fin n → ℚ)}
    (hle : Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) ≤ sumZeroSubspace n)
    (hne_bot : Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) ≠ ⊥)
    (hne_top : Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) ≠ sumZeroSubspace n)
    (hinv : IsInvariantSubspace G (Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))))) :
    let WQ := orthComplementInSumZeroQ VQ
    let W := Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))
    2 ≤ n ∧ W ≤ sumZeroSubspace n ∧ W ≠ ⊥ ∧ W ≠ sumZeroSubspace n ∧ IsInvariantSubspace G W := by
  intro WQ W
  have hVQ : VQ ≤ sumZeroSubspaceQ n := VQ_le_sumZeroQ_of_span_le hle
  have hpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    apply hne_bot
    rw [Submodule.eq_bot_iff]
    intro v _; ext i; exact Fin.elim0 i
  have h2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    apply hne_bot
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv0 : v ∈ sumZeroSubspace 1 := hle hv
    have hsum : v 0 = 0 := by simpa [sumZeroSubspace] using hv0
    ext i
    fin_cases i
    exact hsum
  have hW_le : W ≤ sumZeroSubspace n := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    change ∑ i : Fin n, (w i : ℝ) = 0
    have hws : ∑ i : Fin n, w i = 0 := hw.1
    exact_mod_cast hws
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    apply hne_top
    apply le_antisymm hle
    intro x hx
    have hdecomp := real_decomp_sumZero hpos hVQ x
    have hsumx : ∑ i : Fin n, x i = 0 := hx
    have hPWx : (realProjMat WQ).mulVec x = 0 := by
      have hmem : (realProjMat WQ).mulVec x ∈ W := realProjMat_mulVec_mem WQ x
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    rw [hsumx, zero_div, zero_smul, zero_add, hPWx, add_zero] at hdecomp
    rw [hdecomp]
    exact realProjMat_mulVec_mem VQ x
  have hW_ne_top : W ≠ sumZeroSubspace n := by
    intro htop
    apply hne_bot
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hvW : v ∈ W := htop ▸ hle hv
    have hPV : (realProjMat VQ).mulVec v = v := realProjMat_mulVec_eq_self_of_mem VQ hv
    have hPW : (realProjMat WQ).mulVec v = v := realProjMat_mulVec_eq_self_of_mem WQ hvW
    calc
      v = (realProjMat VQ).mulVec ((realProjMat WQ).mulVec v) := by rw [hPW, hPV]
      _ = (realProjMat VQ * realProjMat WQ).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [realProjMat_mul_orthComplement, Matrix.zero_mulVec]
  have hW_inv : IsInvariantSubspace G W := by
    intro g hg w hw
    have hw_sz : w ∈ sumZeroSubspace n := hW_le hw
    have hw_decomp := real_decomp_sumZero hpos hVQ (permAct g w)
    have hsum_gw : ∑ i : Fin n, permAct g w i = 0 := by
      rw [sum_permAct]; exact hw_sz
    have hPV_w : (realProjMat VQ).mulVec w = 0 := by
      have hPW : (realProjMat WQ).mulVec w = w := realProjMat_mulVec_eq_self_of_mem WQ hw
      rw [← hPW, Matrix.mulVec_mulVec, realProjMat_mul_orthComplement, Matrix.zero_mulVec]
    have hPV_gw : (realProjMat VQ).mulVec (permAct g w) = 0 := by
      rw [realProjMat_comm_permAct VQ hinv hg w, hPV_w, permAct_zero]
    rw [hsum_gw, zero_div, zero_smul, zero_add, hPV_gw, zero_add] at hw_decomp
    rw [hw_decomp]
    exact realProjMat_mulVec_mem WQ (permAct g w)
  exact ⟨h2, hW_le, hW_ne_bot, hW_ne_top, hW_inv⟩

end OrthogonalComplementInSumZero

section RationalFixedPoints

variable {n : ℕ}

/-- If a subgroup `H ≤ S_n` preserves a rational subspace `W` and fixes a nonzero real vector in
`W`, then `H` fixes a nonzero integral vector in `W`. -/
theorem exists_nonzero_int_fixed_in_rational {H : Subgroup (Equiv.Perm (Fin n))}
    (WQ : Submodule ℚ (Fin n → ℚ))
    (hinv : IsInvariantSubspace H (Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))))
    (hex : ∃ v ∈ Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))),
      v ≠ 0 ∧ ∀ h ∈ H, permAct h v = v) :
    ∃ w : Fin n → ℤ, w ≠ 0 ∧
      intCastVec w ∈ Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) ∧
      ∀ h ∈ H, permAct h w = w := by
  classical
  rcases hex with ⟨v₀, hv₀W, hv₀ne, hv₀fix⟩
  let A_H : Matrix (Fin n) (Fin n) ℚ :=
    ((Fintype.card H : ℚ)⁻¹) • ∑ h : H, permMat ℚ h.1
  let Q : Matrix (Fin n) (Fin n) ℚ := A_H * ratProjMat WQ
  have hcard_pos : (0 : ℚ) < Fintype.card H := by
    have : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
    exact_mod_cast this
  have hcard_ne : (Fintype.card H : ℚ) ≠ 0 := ne_of_gt hcard_pos
  have hcard_neR : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast hcard_ne
  have hA_mulVec : ∀ x : Fin n → ℝ,
      (ratMatToReal A_H).mulVec x = ((Fintype.card H : ℝ)⁻¹) • ∑ h : H, permAct h.1 x := by
    intro x
    ext i
    simp only [ratMatToReal, A_H, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_natCast, Rat.cast_sum, Finset.sum_apply, Pi.smul_apply]
    have hperm : ∀ h : H, ∑ j : Fin n, ((permMat ℚ h.1 i j : ℚ) : ℝ) * x j = permAct h.1 x i := by
      intro h
      have hcast : ∀ j, ((permMat ℚ h.1 i j : ℚ) : ℝ) = permMat ℝ h.1 i j := by
        intro j
        by_cases hc : h.1 j = i <;> simp [permMat, hc]
      simp_rw [hcast]
      exact congrFun (permMat_mulVec h.1 x) i
    calc
      ∑ j : Fin n, ((Fintype.card H : ℝ)⁻¹ * ∑ h : H, ((permMat ℚ h.1 i j : ℚ) : ℝ)) * x j
          = (Fintype.card H : ℝ)⁻¹ * ∑ j : Fin n, (∑ h : H, ((permMat ℚ h.1 i j : ℚ) : ℝ) * x j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_assoc, Finset.sum_mul]
      _ = (Fintype.card H : ℝ)⁻¹ * ∑ h : H, ∑ j : Fin n, ((permMat ℚ h.1 i j : ℚ) : ℝ) * x j := by
            rw [Finset.sum_comm]
      _ = (Fintype.card H : ℝ)⁻¹ * ∑ h : H, permAct h.1 x i := by
            simp_rw [hperm]
  have hQ_fix_v0 : (ratMatToReal Q).mulVec v₀ = v₀ := by
    change (ratMatToReal (A_H * ratProjMat WQ)).mulVec v₀ = v₀
    rw [ratMatToReal_mul, ← Matrix.mulVec_mulVec]
    have hPv0 : (realProjMat WQ).mulVec v₀ = v₀ := realProjMat_mulVec_eq_self_of_mem WQ hv₀W
    change (ratMatToReal A_H).mulVec ((realProjMat WQ).mulVec v₀) = v₀
    rw [hPv0, hA_mulVec]
    have hsum : ∑ h : H, permAct h.1 v₀ = (Fintype.card H : ℝ) • v₀ := by
      calc
        ∑ h : H, permAct h.1 v₀ = ∑ _ : H, v₀ :=
          Finset.sum_congr rfl fun h _ => hv₀fix h.1 h.2
        _ = (Fintype.card H) • v₀ := by rw [Finset.sum_const, Finset.card_univ]
        _ = (Fintype.card H : ℝ) • v₀ := (Nat.cast_smul_eq_nsmul ℝ (Fintype.card H) v₀).symm
    rw [hsum, smul_smul, inv_mul_cancel₀ hcard_neR, one_smul]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, ratMatToReal_zero, Matrix.zero_mulVec] at hQ_fix_v0
    exact hv₀ne hQ_fix_v0.symm
  have hex_ij : ∃ i j : Fin n, Q i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQ_ne
    ext i j
    exact hall i j
  rcases hex_ij with ⟨i₀, j₀, hQij⟩
  let q : Fin n → ℚ := Q.mulVec (stdBasisRat j₀)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hqi : q i₀ = Q i₀ j₀ := by
      simp [q, stdBasisRat]
    rw [hq0] at hqi
    exact hQij hqi.symm
  have hqW : ratCastVec q ∈ Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) := by
    rw [← ratMatToReal_mulVec]
    change (ratMatToReal (A_H * ratProjMat WQ)).mulVec (ratCastVec (stdBasisRat j₀)) ∈ _
    rw [ratMatToReal_mul, ← Matrix.mulVec_mulVec, hA_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun h _ => ?_)
    exact hinv h.1 h.2 _ (realProjMat_mulVec_mem WQ _)
  have hq_fix : ∀ h ∈ H, permAct h (ratCastVec q) = ratCastVec q := by
    intro h hh
    rw [← ratMatToReal_mulVec]
    change permAct h ((ratMatToReal (A_H * ratProjMat WQ)).mulVec (ratCastVec (stdBasisRat j₀))) = _
    rw [ratMatToReal_mul, ← Matrix.mulVec_mulVec, hA_mulVec, permAct_smul, permAct_sum]
    congr 1
    let e : H ≃ H := Equiv.mulLeft ⟨h, hh⟩
    calc
      ∑ k : H, permAct h (permAct k.1 ((realProjMat WQ).mulVec (ratCastVec (stdBasisRat j₀))))
          = ∑ k : H, permAct (e k).1 ((realProjMat WQ).mulVec (ratCastVec (stdBasisRat j₀))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← permAct_mul]; rfl
      _ = ∑ k : H, permAct k.1 ((realProjMat WQ).mulVec (ratCastVec (stdBasisRat j₀))) :=
            Equiv.sum_comp e (fun k : H => permAct k.1 ((realProjMat WQ).mulVec (ratCastVec (stdBasisRat j₀))))
  obtain ⟨c, hc, w, hw⟩ := exists_pos_int_mul_ratVec q
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hw0' : (c : ℝ) • ratCastVec q = 0 := by
      rw [hw, hw0]
      ext i; simp [intCastVec]
    have hq0R : ratCastVec q = 0 := (smul_eq_zero.mp hw0').resolve_left hcR
    exact hq_ne (ratCastVec_injective (by simpa [ratCastVec_zero] using hq0R))
  have hwW : intCastVec w ∈ Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) := by
    rw [← hw]
    exact Submodule.smul_mem _ (c : ℝ) hqW
  have hw_fix : ∀ h ∈ H, permAct h w = w := by
    intro h hh
    apply intCastVec_injective
    rw [permAct_intCastVec, ← hw, permAct_smul, hq_fix h hh]
  exact ⟨w, hw_ne, hwW, hw_fix⟩

end RationalFixedPoints

end HerrRehn
