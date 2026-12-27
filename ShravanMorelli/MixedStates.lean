module

public import ShravanMorelli.PureStates

/-!
# Section 3: Mixed-State Bounds via Spin-Reversal Kramers Pairing

This module formalizes Section 3 of the proof of Theorem 1:
1. Kramers pair density matrices `Q(u) = (|u⟩⟨u| + |Ju⟩⟨Ju|) / 2 = spinFlipSymm (|u⟩⟨u|)`.
2. Kramers-paired spectral decomposition of any spin-reversal-invariant density matrix `τ`:
   `τ = ∑_{j=0}^3 w_j Q(u_j)` with `w_0 ≥ w_1 ≥ w_2 ≥ w_3 ≥ 0`, `∑ w_j = 1`, and orthonormal
   paired eigenvectors `{u_j, J u_j}_{j=0}^3`.
3. Regular-tetrahedron Gram matrix `v_i · v_j = 4 δ_{ij} - 1` for the two-body correlation
   triples `v_j` of `Q(u_j)`.
4. Prefix averages `m_1, m_2, m_3, m_4`, Abel summation, total squared-norm bound
   `a^2 + b^2 + c^2 ≤ 3`, and directional Cauchy-Schwarz giving all three signed bounds
   `a + b - c ≤ √3`, `a + c - b ≤ √3`, `b + c - a ≤ √3` for every three-qubit density matrix `ρ`.
-/

@[expose] public section


open scoped Matrix ComplexOrder
open Matrix

namespace ShravanMorelli

/-! ## 1. Kramers Pair States and Their Correlation Gram Inner Products -/

/-- The spin-reversal-paired rank-2 state `Q(u) = (|u⟩⟨u| + |Ju⟩⟨Ju|) / 2`. -/
noncomputable def kramersPair (u : Qubit3 → ℂ) : Mat8 :=
  ((1 / 2 : ℝ) : ℂ) • (pureState u + pureState (spinFlipVec u))

lemma kramersPair_eq_spinFlipSymm (u : Qubit3 → ℂ) :
    kramersPair u = spinFlipSymm (pureState u) := by
  simp only [kramersPair, spinFlipSymm, spinFlipMat_pureState]

lemma kramersPair_posSemidef (u : Qubit3 → ℂ) : (kramersPair u).PosSemidef := by
  rw [kramersPair_eq_spinFlipSymm]
  exact posSemidef_smul_ofReal ((pureState_posSemidef u).add
    (spinFlipMat_posSemidef (pureState_posSemidef u))) (by positivity)

lemma kramersPair_isHermitian (u : Qubit3 → ℂ) : (kramersPair u).IsHermitian :=
  (kramersPair_posSemidef u).isHermitian

lemma kramersPair_fixed (u : Qubit3 → ℂ) : spinFlipMat (kramersPair u) = kramersPair u := by
  rw [kramersPair_eq_spinFlipSymm]
  exact spinFlipSymm_fixed _

lemma kramersPair_trace {u : Qubit3 → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (kramersPair u).trace = 1 := by
  rw [kramersPair_eq_spinFlipSymm]
  exact (spinFlipSymm_isDensityMatrix (pureState_isDensityMatrix hu)).2

lemma corrAB_kramersPair (u : Qubit3 → ℂ) : corrAB (kramersPair u) = corrAB (pureState u) := by
  rw [kramersPair_eq_spinFlipSymm]
  exact corrAB_spinFlipSymm (pureState_isHermitian u)

lemma corrBC_kramersPair (u : Qubit3 → ℂ) : corrBC (kramersPair u) = corrBC (pureState u) := by
  rw [kramersPair_eq_spinFlipSymm]
  exact corrBC_spinFlipSymm (pureState_isHermitian u)

lemma corrCA_kramersPair (u : Qubit3 → ℂ) : corrCA (kramersPair u) = corrCA (pureState u) := by
  rw [kramersPair_eq_spinFlipSymm]
  exact corrCA_spinFlipSymm (pureState_isHermitian u)

/-- Every spin-reversal-invariant Hermitian matrix has zero expectation on odd-weight Pauli strings. -/
lemma trace_pauli3_eq_zero_of_odd_weight {Q : Mat8} (hH : Q.IsHermitian)
    (hfix : spinFlipMat Q = Q) {a b c : Fin 4}
    (hodd : pauliWeight a b c = 1 ∨ pauliWeight a b c = 3) :
    (Q * pauli3 a b c).trace = 0 := by
  have hP : spinFlipMat (pauli3 a b c) = -pauli3 a b c := by
    rw [spinFlipMat_pauli3]
    rcases hodd with h1 | h3
    · rw [h1]; simp
    · rw [h3]; norm_num
  have hneg : (Q * pauli3 a b c).trace = -(Q * pauli3 a b c).trace := by
    calc
      (Q * pauli3 a b c).trace
          = star (Q * pauli3 a b c).trace :=
            (star_trace_mul_of_isHermitian hH (pauli3_isHermitian a b c)).symm
      _ = (spinFlipMat (Q * pauli3 a b c)).trace := (spinFlipMat_trace _).symm
      _ = (spinFlipMat Q * spinFlipMat (pauli3 a b c)).trace := by rw [spinFlipMat_mul]
      _ = (Q * (-pauli3 a b c)).trace := by rw [hfix, hP]
      _ = -(Q * pauli3 a b c).trace := by rw [Matrix.mul_neg, Matrix.trace_neg]
  have h2 : (2 : ℂ) * (Q * pauli3 a b c).trace = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma dotProduct_star_symm_zero {u v : Qubit3 → ℂ} (h : star u ⬝ᵥ v = 0) :
    star v ⬝ᵥ u = 0 := by
  have h1 : star (star u ⬝ᵥ v) = 0 := by rw [h, star_zero]
  rw [star_dotProduct, star_star] at h1
  exact h1

lemma dotProduct_star_spinFlipVec_left_zero {u v : Qubit3 → ℂ}
    (h : star u ⬝ᵥ spinFlipVec v = 0) :
    star (spinFlipVec u) ⬝ᵥ v = 0 := by
  have h1 := dotProduct_star_spinFlipVec u (spinFlipVec v)
  rw [spinFlipVec_spinFlipVec, dotProduct_neg, dotProduct_star_symm_zero h] at h1
  have : -(star (spinFlipVec u) ⬝ᵥ v) = 0 := by simpa using h1
  exact neg_eq_zero.mp this

lemma trace_kramersPair_mul_self {u : Qubit3 → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (kramersPair u * kramersPair u).trace = (1 / 2 : ℂ) := by
  have hJu : star (spinFlipVec u) ⬝ᵥ spinFlipVec u = 1 := by
    rw [dotProduct_star_spinFlipVec, hu]
  have huJu : star u ⬝ᵥ spinFlipVec u = 0 := dotProduct_star_self_spinFlipVec u
  have hJuu : star (spinFlipVec u) ⬝ᵥ u = 0 := dotProduct_star_symm_zero huJu
  have hsq : (pureState u + pureState (spinFlipVec u)) *
      (pureState u + pureState (spinFlipVec u)) =
      pureState u + pureState (spinFlipVec u) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      pureState_mul_self_of_norm_one hu, pureState_mul_self_of_norm_one hJu,
      pureState_mul_eq_zero_of_orth huJu, pureState_mul_eq_zero_of_orth hJuu]
    simp
  simp only [kramersPair, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq,
    Matrix.trace_smul, Matrix.trace_add, pureState_trace, hu, hJu, smul_eq_mul]
  push_cast
  ring

lemma kramersPair_mul_eq_zero_of_orth {u v : Qubit3 → ℂ}
    (h1 : star u ⬝ᵥ v = 0) (h2 : star u ⬝ᵥ spinFlipVec v = 0) :
    kramersPair u * kramersPair v = 0 := by
  have h3 : star (spinFlipVec u) ⬝ᵥ v = 0 := dotProduct_star_spinFlipVec_left_zero h2
  have h4 : star (spinFlipVec u) ⬝ᵥ spinFlipVec v = 0 := by
    rw [dotProduct_star_spinFlipVec]
    exact dotProduct_star_symm_zero h1
  simp only [kramersPair, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    pureState_mul_eq_zero_of_orth h1, pureState_mul_eq_zero_of_orth h2,
    pureState_mul_eq_zero_of_orth h3, pureState_mul_eq_zero_of_orth h4]
  simp

/-! ## 2. Kramers-Paired Spectral Decomposition via Projection Peeling -/

/-- Partial Kramers-paired orthonormal eigenbasis of `τ` of size `k` (giving `2k` orthonormal
eigenvectors `{u_i, J u_i}_{i < k}`). -/
private structure KramersPartial (τ : Mat8) (k : ℕ) where
  u : Fin k → (Qubit3 → ℂ)
  lam : Fin k → ℝ
  norm_one : ∀ i, star (u i) ⬝ᵥ u i = 1
  orth : ∀ i j, i ≠ j → star (u i) ⬝ᵥ u j = 0
  orth_flip : ∀ i j, star (u i) ⬝ᵥ spinFlipVec (u j) = 0
  eig : ∀ i, τ *ᵥ u i = (lam i : ℂ) • u i

private lemma pureState_mulVec (w x : Qubit3 → ℂ) :
    pureState w *ᵥ x = (star w ⬝ᵥ x) • w := by
  ext i
  simp only [mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma isHermitian_dotProduct_mulVec {M : Mat8} (hH : M.IsHermitian) (x y : Qubit3 → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (M *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hH.eq]

/-- Helper: projection onto the span of `{u_i, J u_i}_{i < k}`. -/
private def kramersProj {τ : Mat8} {k : ℕ} (P : KramersPartial τ k) : Mat8 :=
  ∑ i : Fin k, (pureState (P.u i) + pureState (spinFlipVec (P.u i)))

private lemma kramersProj_isHermitian {τ : Mat8} {k : ℕ} (P : KramersPartial τ k) :
    (kramersProj P).IsHermitian := by
  change (kramersProj P)ᴴ = kramersProj P
  simp only [kramersProj, Matrix.conjTranspose_sum, Matrix.conjTranspose_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(pureState_isHermitian (P.u i)).eq, (pureState_isHermitian (spinFlipVec (P.u i))).eq]

private lemma kramersProj_trace {τ : Mat8} {k : ℕ} (P : KramersPartial τ k) :
    (kramersProj P).trace = (2 * k : ℂ) := by
  simp only [kramersProj, Matrix.trace_sum, Matrix.trace_add, pureState_trace]
  have hterm : ∀ i : Fin k,
      star (P.u i) ⬝ᵥ P.u i + star (spinFlipVec (P.u i)) ⬝ᵥ spinFlipVec (P.u i) = 2 := by
    intro i
    rw [dotProduct_star_spinFlipVec, P.norm_one i]
    norm_num
  simp_rw [hterm]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

private lemma kramersProj_mulVec {τ : Mat8} {k : ℕ} (P : KramersPartial τ k) (x : Qubit3 → ℂ) :
    kramersProj P *ᵥ x =
      ∑ i : Fin k, ((star (P.u i) ⬝ᵥ x) • P.u i +
        (star (spinFlipVec (P.u i)) ⬝ᵥ x) • spinFlipVec (P.u i)) := by
  simp only [kramersProj, Matrix.sum_mulVec, Matrix.add_mulVec, pureState_mulVec]

private lemma kramersProj_mulVec_u {τ : Mat8} {k : ℕ} (P : KramersPartial τ k) (j : Fin k) :
    kramersProj P *ᵥ P.u j = P.u j := by
  rw [kramersProj_mulVec]
  rw [Finset.sum_eq_single j]
  · rw [P.norm_one j, one_smul, dotProduct_star_symm_zero (P.orth_flip j j), zero_smul, add_zero]
  · intro i _ hij
    rw [P.orth i j hij, zero_smul, dotProduct_star_spinFlipVec_left_zero (P.orth_flip i j),
      zero_smul, add_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma kramersProj_mulVec_flip {τ : Mat8} {k : ℕ} (P : KramersPartial τ k) (j : Fin k) :
    kramersProj P *ᵥ spinFlipVec (P.u j) = spinFlipVec (P.u j) := by
  rw [kramersProj_mulVec]
  rw [Finset.sum_eq_single j]
  · rw [P.orth_flip j j, zero_smul, zero_add, dotProduct_star_spinFlipVec, P.norm_one j, one_smul]
  · intro i _ hij
    have hflip : star (spinFlipVec (P.u i)) ⬝ᵥ spinFlipVec (P.u j) = 0 := by
      rw [dotProduct_star_spinFlipVec]
      exact P.orth j i hij.symm
    rw [P.orth_flip i j, zero_smul, hflip, zero_smul, add_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma kramersProj_mul_self {τ : Mat8} {k : ℕ} (P : KramersPartial τ k) :
    kramersProj P * kramersProj P = kramersProj P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← Matrix.mulVec_mulVec, kramersProj_mulVec P x]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_add, Matrix.mulVec_smul,
    kramersProj_mulVec_u, kramersProj_mulVec_flip]

/-- Peeling step: if `k < 4`, we can extend a partial Kramers eigenbasis of `τ` by one more
orthonormal pair `{v, Jv}` of eigenvectors. -/
private lemma kramers_extend_step {τ : Mat8} (hτ_psd : τ.PosSemidef)
    (hτ_fix : spinFlipMat τ = τ) {k : ℕ} (hk : k < 4) (P : KramersPartial τ k) :
    ∃ (v : Qubit3 → ℂ) (lam : ℝ),
      star v ⬝ᵥ v = 1 ∧
      (∀ i, star (P.u i) ⬝ᵥ v = 0) ∧
      (∀ i, star (P.u i) ⬝ᵥ spinFlipVec v = 0) ∧
      τ *ᵥ v = (lam : ℂ) • v := by
  let E : Mat8 := kramersProj P
  let Q : Mat8 := 1 - E
  have hEH : E.IsHermitian := kramersProj_isHermitian P
  have hQH : Q.IsHermitian := Matrix.isHermitian_one.sub hEH
  have hEE : E * E = E := kramersProj_mul_self P
  have hQQ : Q * Q = Q := by
    calc
      (1 - E) * (1 - E) = 1 - E - E + E * E := by noncomm_ring
      _ = 1 - E := by rw [hEE]; abel
  let M₀ : Mat8 := τ + 1
  have hM₀H : M₀.IsHermitian := hτ_psd.isHermitian.add Matrix.isHermitian_one
  let M : Mat8 := Q * M₀ * Q
  have hMH : M.IsHermitian := by
    change (Q * M₀ * Q)ᴴ = Q * M₀ * Q
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQH.eq, hM₀H.eq, Matrix.mul_assoc]
  have hM_split : M = Q * τ * Q + Q := by
    calc
      Q * (τ + 1) * Q = Q * τ * Q + Q * 1 * Q := by noncomm_ring
      _ = Q * τ * Q + Q := by rw [Matrix.mul_one, hQQ]
  have hQτQ_psd : (Q * τ * Q).PosSemidef := by
    have h1 := hτ_psd.mul_mul_conjTranspose_same Q
    rwa [hQH.eq] at h1
  have hQτQ_tr_nonneg : 0 ≤ ((Q * τ * Q).trace).re :=
    (RCLike.nonneg_iff.mp hQτQ_psd.trace_nonneg).1
  have hQ_tr : Q.trace = (8 - 2 * k : ℂ) := by
    simp only [Q, E, Matrix.trace_sub, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
      kramersProj_trace P]
    norm_num
  have hM_tr_pos : 0 < (M.trace).re := by
    rw [hM_split, Matrix.trace_add, Complex.add_re, hQ_tr]
    have hk_real : (k : ℝ) < 4 := Nat.cast_lt.mpr hk
    have hreQ : ((8 - 2 * (k : ℂ))).re = 8 - 2 * (k : ℝ) := by simp
    rw [hreQ]
    linarith
  have hM_ne : M ≠ 0 := by
    intro h0
    rw [h0, Matrix.trace_zero, Complex.zero_re] at hM_tr_pos
    exact lt_irrefl 0 hM_tr_pos
  obtain ⟨w, t, ht_ne, hw_ne, hMw⟩ := hMH.exists_eigenvector_of_ne_zero hM_ne
  have hMw' : M *ᵥ w = (t : ℂ) • w := by
    simpa [Complex.real_smul] using hMw
  -- Normalize `w`
  let s : ℝ := ∑ x : Qubit3, Complex.normSq (w x)
  have hs_pos : 0 < s := by
    have hex : ∃ x : Qubit3, w x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw_ne (funext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    have hpos0 : 0 < Complex.normSq (w x₀) := Complex.normSq_pos.mpr hx₀
    have hle : Complex.normSq (w x₀) ≤ s :=
      Finset.single_le_sum (f := fun x : Qubit3 => Complex.normSq (w x))
        (fun x _ => Complex.normSq_nonneg _) (Finset.mem_univ x₀)
    linarith
  let nrm : ℝ := Real.sqrt s
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hs_pos
  let v : Qubit3 → ℂ := ((1 / nrm : ℝ) : ℂ) • w
  have hv_norm : star v ⬝ᵥ v = 1 := by
    simp only [v, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_star_self_eq_sum_normSq]
    have hsum_cast : (∑ i : Qubit3, (Complex.normSq (w i) : ℂ)) = (s : ℂ) := by
      simp [s]
    rw [hsum_cast]
    have hsq : nrm ^ 2 = s := Real.sq_sqrt hs_pos.le
    have hreal : (1 / nrm : ℝ) * ((1 / nrm : ℝ) * s) = 1 := by
      rw [← hsq]
      field_simp [hnrm_pos.ne']
    exact_mod_cast hreal
  have hMv : M *ᵥ v = (t : ℂ) • v := by
    change M *ᵥ (((1 / nrm : ℝ) : ℂ) • w) = (t : ℂ) • (((1 / nrm : ℝ) : ℂ) • w)
    rw [Matrix.mulVec_smul, hMw', smul_comm]
  -- Orthogonality of `v` to `{u_i, J u_i}`
  have hQ_u : ∀ i : Fin k, Q *ᵥ P.u i = 0 := by
    intro i
    simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, E, kramersProj_mulVec_u, sub_self]
  have hQ_flip : ∀ i : Fin k, Q *ᵥ spinFlipVec (P.u i) = 0 := by
    intro i
    simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, E, kramersProj_mulVec_flip, sub_self]
  have horth_u : ∀ i : Fin k, star (P.u i) ⬝ᵥ v = 0 := by
    intro i
    have hMu : M *ᵥ P.u i = 0 := by
      simp only [M, ← Matrix.mulVec_mulVec, hQ_u i, Matrix.mulVec_zero]
    have h1 : (t : ℂ) * (star (P.u i) ⬝ᵥ v) = 0 := by
      calc
        (t : ℂ) * (star (P.u i) ⬝ᵥ v)
            = star (P.u i) ⬝ᵥ ((t : ℂ) • v) := by
              rw [dotProduct_smul (t : ℂ) (star (P.u i)) v, smul_eq_mul]
        _ = star (P.u i) ⬝ᵥ (M *ᵥ v) := by rw [hMv]
        _ = star (M *ᵥ P.u i) ⬝ᵥ v := isHermitian_dotProduct_mulVec hMH (P.u i) v
        _ = 0 := by rw [hMu, star_zero, zero_dotProduct]
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
    exact (mul_eq_zero.mp h1).resolve_left ht_c
  have horth_Ju : ∀ i : Fin k, star (spinFlipVec (P.u i)) ⬝ᵥ v = 0 := by
    intro i
    have hMJu : M *ᵥ spinFlipVec (P.u i) = 0 := by
      simp only [M, ← Matrix.mulVec_mulVec, hQ_flip i, Matrix.mulVec_zero]
    have h1 : (t : ℂ) * (star (spinFlipVec (P.u i)) ⬝ᵥ v) = 0 := by
      calc
        (t : ℂ) * (star (spinFlipVec (P.u i)) ⬝ᵥ v)
            = star (spinFlipVec (P.u i)) ⬝ᵥ ((t : ℂ) • v) := by
              rw [dotProduct_smul (t : ℂ) (star (spinFlipVec (P.u i))) v, smul_eq_mul]
        _ = star (spinFlipVec (P.u i)) ⬝ᵥ (M *ᵥ v) := by rw [hMv]
        _ = star (M *ᵥ spinFlipVec (P.u i)) ⬝ᵥ v :=
              isHermitian_dotProduct_mulVec hMH (spinFlipVec (P.u i)) v
        _ = 0 := by rw [hMJu, star_zero, zero_dotProduct]
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
    exact (mul_eq_zero.mp h1).resolve_left ht_c
  have horth_flip : ∀ i : Fin k, star (P.u i) ⬝ᵥ spinFlipVec v = 0 := by
    intro i
    have h1 := dotProduct_star_spinFlipVec (P.u i) v
    have h2 : star (spinFlipVec v) ⬝ᵥ P.u i = 0 := by
      have h3 := dotProduct_star_spinFlipVec (P.u i) (spinFlipVec v)
      rw [spinFlipVec_spinFlipVec, dotProduct_neg, horth_Ju i, neg_zero] at h3
      exact h3.symm
    exact dotProduct_star_symm_zero h2
  -- Show `Q *ᵥ v = v`
  have hQv : Q *ᵥ v = v := by
    have hEv : E *ᵥ v = 0 := by
      rw [kramersProj_mulVec]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [horth_u i, horth_Ju i, zero_smul, zero_smul, add_zero]
    simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, hEv, sub_zero]
  -- Show `Q *ᵥ (M₀ *ᵥ v) = M₀ *ᵥ v`
  have hQM0v : Q *ᵥ (M₀ *ᵥ v) = M₀ *ᵥ v := by
    have hEM0v : E *ᵥ (M₀ *ᵥ v) = 0 := by
      rw [kramersProj_mulVec]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hM0u : M₀ *ᵥ P.u i = ((P.lam i + 1 : ℝ) : ℂ) • P.u i := by
        simp only [M₀, Matrix.add_mulVec, Matrix.one_mulVec, P.eig i]
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have hM0Ju : M₀ *ᵥ spinFlipVec (P.u i) = ((P.lam i + 1 : ℝ) : ℂ) • spinFlipVec (P.u i) := by
        have hτJu : τ *ᵥ spinFlipVec (P.u i) = (P.lam i : ℂ) • spinFlipVec (P.u i) := by
          rw [spinFlipMat_fixed_mulVec hτ_fix, P.eig i, spinFlipVec_smul_real]
        simp only [M₀, Matrix.add_mulVec, Matrix.one_mulVec, hτJu]
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have h1 : star (P.u i) ⬝ᵥ (M₀ *ᵥ v) = 0 := by
        rw [isHermitian_dotProduct_mulVec hM₀H, hM0u, star_smul, smul_dotProduct, horth_u i,
          smul_zero]
      have h2 : star (spinFlipVec (P.u i)) ⬝ᵥ (M₀ *ᵥ v) = 0 := by
        rw [isHermitian_dotProduct_mulVec hM₀H, hM0Ju, star_smul, smul_dotProduct, horth_Ju i,
          smul_zero]
      rw [h1, h2, zero_smul, zero_smul, add_zero]
    simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, hEM0v, sub_zero]
  -- Deduce `τ *ᵥ v = (t - 1) • v`
  have hτv : τ *ᵥ v = ((t - 1 : ℝ) : ℂ) • v := by
    have hM0v : M₀ *ᵥ v = (t : ℂ) • v := by
      calc
        M₀ *ᵥ v = Q *ᵥ (M₀ *ᵥ v) := hQM0v.symm
        _ = Q *ᵥ (M₀ *ᵥ (Q *ᵥ v)) := by rw [hQv]
        _ = M *ᵥ v := by simp only [M, ← Matrix.mulVec_mulVec]
        _ = (t : ℂ) • v := hMv
    ext x
    have hx := congrFun hM0v x
    simp only [M₀, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hx ⊢
    push_cast
    linear_combination hx
  exact ⟨v, t - 1, hv_norm, horth_u, horth_flip, hτv⟩

/-- Construct a `KramersPartial τ k` for any `k ≤ 4` by iterating `kramers_extend_step`. -/
private lemma exists_kramersPartial {τ : Mat8} (hτ_psd : τ.PosSemidef)
    (hτ_fix : spinFlipMat τ = τ) : ∀ k ≤ 4, Nonempty (KramersPartial τ k)
  | 0, _ =>
    ⟨{ u := fun i => Fin.elim0 i
       lam := fun i => Fin.elim0 i
       norm_one := fun i => Fin.elim0 i
       orth := fun i => Fin.elim0 i
       orth_flip := fun i => Fin.elim0 i
       eig := fun i => Fin.elim0 i }⟩
  | k + 1, hk => by
    obtain ⟨P⟩ := exists_kramersPartial hτ_psd hτ_fix k (Nat.le_of_succ_le hk)
    obtain ⟨v, lam, hv_norm, horth_u, horth_flip, hτv⟩ :=
      kramers_extend_step hτ_psd hτ_fix (Nat.lt_of_succ_le hk) P
    refine ⟨{
      u := Fin.snoc P.u v
      lam := Fin.snoc P.lam lam
      norm_one := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hv_norm
        · simpa using P.norm_one j
      orth := fun i j => by
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro hij; exact (hij rfl).elim
          · intro _; simpa using dotProduct_star_symm_zero (horth_u j')
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _; simpa using horth_u i'
          · intro hij
            have hij' : i' ≠ j' := fun h => hij (by rw [h])
            simpa using P.orth i' j' hij'
      orth_flip := fun i j => by
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simpa using dotProduct_star_self_spinFlipVec v
          · have h1 := dotProduct_star_spinFlipVec_left_zero (horth_flip j')
            have h2 := dotProduct_star_spinFlipVec v (spinFlipVec (P.u j'))
            -- Use antiunitarity: `⟨v, J(u j')⟩ = -⟨u j', J v⟩ = 0`
            have h3 : star v ⬝ᵥ spinFlipVec (P.u j') = 0 := by
              have h4 := dotProduct_star_spinFlipVec (P.u j') v
              have h5 : star (spinFlipVec (P.u j')) ⬝ᵥ spinFlipVec v = 0 := by
                rw [dotProduct_star_spinFlipVec]
                exact dotProduct_star_symm_zero (horth_u j')
              -- Directly: `star (J(J v)) ⬝ᵥ J(u j') = star (u j') ⬝ᵥ J v = 0`
              have h6 := dotProduct_star_spinFlipVec (spinFlipVec v) (P.u j')
              rw [spinFlipVec_spinFlipVec, star_neg, neg_dotProduct] at h6
              have : -(star v ⬝ᵥ spinFlipVec (P.u j')) = 0 := h6.trans (horth_flip j')
              exact neg_eq_zero.mp this
            simpa using h3
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simpa using horth_flip i'
          · simpa using P.orth_flip i' j'
      eig := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hτv
        · simpa using P.eig j
    }⟩

/-- Every tuple `f : Fin n → ℝ` can be permuted into descending order (`Antitone`). -/
private lemma exists_perm_antitone : ∀ (n : ℕ) (f : Fin n → ℝ),
    ∃ σ : Equiv.Perm (Fin n), Antitone (f ∘ σ)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | n + 1, f => by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1))) f
      Finset.univ_nonempty
    let swap0 : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 m
    let g : Fin n → ℝ := fun i => f (swap0 i.succ)
    obtain ⟨τ, hτ⟩ := exists_perm_antitone n g
    -- Lift `τ : Perm (Fin n)` to fix `0` and permute `Fin.succ`
    let liftτ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun i => (τ i).succ)
        invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
        left_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    refine ⟨liftτ.trans swap0, ?_⟩
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _
      simp only [Function.comp_apply, Equiv.trans_apply, liftτ, Equiv.coe_fn_mk, Fin.cases_zero,
        swap0, Equiv.swap_apply_left]
      exact hm _ (Finset.mem_univ _)
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ i'.val) hij)).elim
      · intro hij
        have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        simpa only [Function.comp_apply, Equiv.trans_apply, liftτ, Equiv.coe_fn_mk,
          Fin.cases_succ, g] using hτ hij'

/-- **Kramers-paired spectral decomposition**:
Every spin-reversal-invariant three-qubit density matrix `τ` decomposes as
`τ = ∑_{j=0}^3 w_j Q(u_j)` with `w_0 ≥ w_1 ≥ w_2 ≥ w_3 ≥ 0`, `∑ w_j = 1`, and orthonormal
paired state vectors `{u_j, J u_j}_{j=0}^3`. -/
theorem exists_kramers_decomposition {τ : Mat8} (hτ : IsDensityMatrix τ)
    (hτ_fix : spinFlipMat τ = τ) :
    ∃ (u : Fin 4 → (Qubit3 → ℂ)) (w : Fin 4 → ℝ),
      Antitone w ∧
      (∀ i, 0 ≤ w i) ∧
      (∑ i : Fin 4, w i = 1) ∧
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
      (∀ i j, i ≠ j → star (u i) ⬝ᵥ u j = 0) ∧
      (∀ i j, star (u i) ⬝ᵥ spinFlipVec (u j) = 0) ∧
      τ = ∑ i : Fin 4, (w i : ℂ) • kramersPair (u i) := by
  obtain ⟨P⟩ := exists_kramersPartial hτ.1 hτ_fix 4 (le_refl 4)
  -- Show `kramersProj P = 1` via `PosSemidef.trace_eq_zero_iff`
  let E : Mat8 := kramersProj P
  let R : Mat8 := 1 - E
  have hEH : E.IsHermitian := kramersProj_isHermitian P
  have hRH : R.IsHermitian := Matrix.isHermitian_one.sub hEH
  have hEE : E * E = E := kramersProj_mul_self P
  have hRR : R * R = R := by
    calc
      (1 - E) * (1 - E) = 1 - E - E + E * E := by noncomm_ring
      _ = 1 - E := by rw [hEE]; abel
  have hR_psd : R.PosSemidef := by
    have h1 := Matrix.posSemidef_conjTranspose_mul_self R
    rwa [hRH.eq, hRR] at h1
  have hR_tr : R.trace = 0 := by
    simp only [R, E, Matrix.trace_sub, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
      kramersProj_trace P]
    norm_num
  have hR_zero : R = 0 := hR_psd.trace_eq_zero_iff.mp hR_tr
  have hE_one : E = 1 := (sub_eq_zero.mp hR_zero).symm
  -- Express `τ = ∑ i, (2 * P.lam i) • kramersPair (P.u i)`
  have hτ_decomp : τ = ∑ i : Fin 4, ((2 * P.lam i : ℝ) : ℂ) • kramersPair (P.u i) := by
    calc
      τ = τ * 1 := (Matrix.mul_one τ).symm
      _ = τ * E := by rw [hE_one]
      _ = ∑ i : Fin 4, (τ * pureState (P.u i) + τ * pureState (spinFlipVec (P.u i))) := by
            simp only [E, kramersProj, Matrix.mul_sum, Matrix.mul_add]
      _ = ∑ i : Fin 4, ((2 * P.lam i : ℝ) : ℂ) • kramersPair (P.u i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hτJu : τ *ᵥ spinFlipVec (P.u i) = (P.lam i : ℂ) • spinFlipVec (P.u i) := by
              rw [spinFlipMat_fixed_mulVec hτ_fix, P.eig i, spinFlipVec_smul_real]
            rw [mul_pureState_of_mulVec (P.eig i), mul_pureState_of_mulVec hτJu]
            simp only [kramersPair, smul_add, smul_smul]
            have hcoef : ((2 * P.lam i : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = (P.lam i : ℂ) := by
              push_cast; ring
            rw [hcoef]
  -- Nonnegativity of weights `2 * P.lam i`
  have hlam_nonneg : ∀ i : Fin 4, 0 ≤ 2 * P.lam i := by
    intro i
    have hnn := hτ.1.re_dotProduct_nonneg (P.u i)
    have hval : (star (P.u i) ⬝ᵥ (τ *ᵥ P.u i)).re = P.lam i := by
      rw [P.eig i, dotProduct_smul, P.norm_one i, smul_eq_mul, mul_one, Complex.ofReal_re]
    change 0 ≤ (star (P.u i) ⬝ᵥ (τ *ᵥ P.u i)).re at hnn
    linarith
  -- Sort weights into descending order
  let w₀ : Fin 4 → ℝ := fun i => 2 * P.lam i
  obtain ⟨σ, hσ⟩ := exists_perm_antitone 4 w₀
  let u : Fin 4 → (Qubit3 → ℂ) := P.u ∘ σ
  let w : Fin 4 → ℝ := w₀ ∘ σ
  have hdecomp : τ = ∑ i : Fin 4, (w i : ℂ) • kramersPair (u i) := by
    rw [hτ_decomp]
    exact (Equiv.sum_comp σ (fun j => (w₀ j : ℂ) • kramersPair (P.u j))).symm
  have hsum_w : ∑ i : Fin 4, w i = 1 := by
    have htr := congrArg Matrix.trace hdecomp
    rw [hτ.2, Matrix.trace_sum] at htr
    have hterm : ∀ i : Fin 4, ((w i : ℂ) • kramersPair (u i)).trace = (w i : ℂ) := fun i => by
      dsimp only [u, Function.comp_apply]
      rw [Matrix.trace_smul, kramersPair_trace (P.norm_one (σ i)), smul_eq_mul, mul_one]
    simp_rw [hterm] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  exact ⟨u, w, hσ, fun i => hlam_nonneg (σ i), hsum_w,
    fun i => P.norm_one (σ i),
    fun i j hij => P.orth (σ i) (σ j) (fun h => hij (σ.injective h)),
    fun i j => P.orth_flip (σ i) (σ j),
    hdecomp⟩

/-! ## 3. Correlation Triples, Tetrahedron Gram Matrix, and Abel Summation -/

/-- A triple of `3 × 3` real two-body correlation matrices `(T_{AB}, T_{BC}, T_{CA})`. -/
abbrev CorrTriple := Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ

/-- Two-body correlation triple of a three-qubit matrix `ρ`. -/
def corrTriple (ρ : Mat8) : CorrTriple :=
  (corrAB ρ, corrBC ρ, corrCA ρ)

/-- Euclidean inner product on `ℝ^{27} ≃ M_3(ℝ)^3`. -/
def tripleInner (x y : CorrTriple) : ℝ :=
  matInner x.1 y.1 + matInner x.2.1 y.2.1 + matInner x.2.2 y.2.2

/-- Squared Euclidean norm `‖x‖^2 = ⟨x, x⟩` on correlation triples. -/
def tripleNormSq (x : CorrTriple) : ℝ :=
  tripleInner x x

/-- Componentwise addition of correlation triples. -/
def tripleAdd (x y : CorrTriple) : CorrTriple :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

/-- Componentwise real scalar multiplication of correlation triples. -/
def tripleSmul (r : ℝ) (x : CorrTriple) : CorrTriple :=
  (r • x.1, r • x.2.1, r • x.2.2)

lemma tripleNormSq_eq_frobNormSq (x : CorrTriple) :
    tripleNormSq x = frobNormSq x.1 + frobNormSq x.2.1 + frobNormSq x.2.2 := by
  simp only [tripleNormSq, tripleInner, matInner_self]

lemma tripleNormSq_nonneg (x : CorrTriple) : 0 ≤ tripleNormSq x := by
  rw [tripleNormSq_eq_frobNormSq]
  linarith [frobNormSq_nonneg x.1, frobNormSq_nonneg x.2.1, frobNormSq_nonneg x.2.2]

lemma tripleInner_comm (x y : CorrTriple) : tripleInner x y = tripleInner y x := by
  simp only [tripleInner, matInner_comm]

lemma tripleInner_add_right (x y z : CorrTriple) :
    tripleInner x (tripleAdd y z) = tripleInner x y + tripleInner x z := by
  simp only [tripleInner, tripleAdd, matInner_add_right]
  ring

lemma tripleInner_add_left (x y z : CorrTriple) :
    tripleInner (tripleAdd x y) z = tripleInner x z + tripleInner y z := by
  rw [tripleInner_comm, tripleInner_add_right, tripleInner_comm x z, tripleInner_comm y z]

lemma tripleInner_smul_right (r : ℝ) (x y : CorrTriple) :
    tripleInner x (tripleSmul r y) = r * tripleInner x y := by
  simp only [tripleInner, tripleSmul, matInner_smul_right]
  ring

lemma tripleInner_smul_left (r : ℝ) (x y : CorrTriple) :
    tripleInner (tripleSmul r x) y = r * tripleInner x y := by
  rw [tripleInner_comm, tripleInner_smul_right, tripleInner_comm]

lemma corrTriple_add (ρ₁ ρ₂ : Mat8) :
    corrTriple (ρ₁ + ρ₂) = tripleAdd (corrTriple ρ₁) (corrTriple ρ₂) := by
  simp only [corrTriple, tripleAdd, corrAB_add, corrBC_add, corrCA_add]

lemma corrTriple_smul_ofReal (r : ℝ) (ρ : Mat8) :
    corrTriple ((r : ℂ) • ρ) = tripleSmul r (corrTriple ρ) := by
  simp only [corrTriple, tripleSmul, corrAB_smul_ofReal, corrBC_smul_ofReal, corrCA_smul_ofReal]

/-- Cauchy-Schwarz inequality on `ℝ^{27}`: `(⟨x, y⟩)^2 ≤ ‖x‖^2 ‖y‖^2`. -/
lemma tripleInner_sq_le (x y : CorrTriple) :
    (tripleInner x y) ^ 2 ≤ tripleNormSq x * tripleNormSq y := by
  have h1 := matInner_le_frobNorm_mul x.1 y.1
  have h2 := matInner_le_frobNorm_mul x.2.1 y.2.1
  have h3 := matInner_le_frobNorm_mul x.2.2 y.2.2
  have hn1 := neg_frobNorm_mul_le_matInner x.1 y.1
  have hn2 := neg_frobNorm_mul_le_matInner x.2.1 y.2.1
  have hn3 := neg_frobNorm_mul_le_matInner x.2.2 y.2.2
  let a₁ := frobNorm x.1; let a₂ := frobNorm x.2.1; let a₃ := frobNorm x.2.2
  let b₁ := frobNorm y.1; let b₂ := frobNorm y.2.1; let b₃ := frobNorm y.2.2
  have hsum_le : |tripleInner x y| ≤ a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
    rw [abs_le]
    constructor <;> dsimp [tripleInner, a₁, a₂, a₃, b₁, b₂, b₃] <;> linarith
  have hab_nonneg : 0 ≤ a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
    have := mul_nonneg (frobNorm_nonneg x.1) (frobNorm_nonneg y.1)
    have := mul_nonneg (frobNorm_nonneg x.2.1) (frobNorm_nonneg y.2.1)
    have := mul_nonneg (frobNorm_nonneg x.2.2) (frobNorm_nonneg y.2.2)
    linarith
  have hsq1 : (tripleInner x y) ^ 2 ≤ (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (tripleInner x y)]
  have hsq2 : (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ^ 2 ≤
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
      sq_nonneg (a₂ * b₃ - a₃ * b₂)]
  have hnx : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = tripleNormSq x := by
    rw [tripleNormSq_eq_frobNormSq]; simp only [a₁, a₂, a₃, frobNorm_sq]
  have hny : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = tripleNormSq y := by
    rw [tripleNormSq_eq_frobNormSq]; simp only [b₁, b₂, b₃, frobNorm_sq]
  rw [← hnx, ← hny]
  exact le_trans hsq1 hsq2

private lemma sum_fin4_three_even_split (f : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h00s : ∀ c : Fin 3, f 0 0 c.succ = 0)
    (h0s0 : ∀ b : Fin 3, f 0 b.succ 0 = 0)
    (hs00 : ∀ a : Fin 3, f a.succ 0 0 = 0)
    (hsss : ∀ a b c : Fin 3, f a.succ b.succ c.succ = 0) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c =
      f 0 0 0 +
        (∑ a : Fin 3, ∑ b : Fin 3, f a.succ b.succ 0) +
        (∑ b : Fin 3, ∑ c : Fin 3, f 0 b.succ c.succ) +
        (∑ c : Fin 3, ∑ a : Fin 3, f a.succ 0 c.succ) := by
  rw [Fin.sum_univ_succ]
  have hA0 : ∑ b : Fin 4, ∑ c : Fin 4, f 0 b c =
      f 0 0 0 + ∑ b : Fin 3, ∑ c : Fin 3, f 0 b.succ c.succ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [h00s, Finset.sum_const_zero, add_zero]
    congr 1
    calc
      ∑ b : Fin 3, ∑ c : Fin 4, f 0 b.succ c
          = ∑ b : Fin 3, (f 0 b.succ 0 + ∑ c : Fin 3, f 0 b.succ c.succ) :=
            Finset.sum_congr rfl fun b _ => Fin.sum_univ_succ _
      _ = ∑ b : Fin 3, ∑ c : Fin 3, f 0 b.succ c.succ := by
            simp only [h0s0, zero_add]
  have hAs : ∑ a : Fin 3, ∑ b : Fin 4, ∑ c : Fin 4, f a.succ b c =
      (∑ c : Fin 3, ∑ a : Fin 3, f a.succ 0 c.succ) +
        (∑ a : Fin 3, ∑ b : Fin 3, f a.succ b.succ 0) := by
    have hinner : ∀ a : Fin 3,
        ∑ b : Fin 4, ∑ c : Fin 4, f a.succ b c =
          (∑ c : Fin 3, f a.succ 0 c.succ) + (∑ b : Fin 3, f a.succ b.succ 0) := by
      intro a
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hs00 a, zero_add]
      congr 1
      calc
        ∑ b : Fin 3, ∑ c : Fin 4, f a.succ b.succ c
            = ∑ b : Fin 3, (f a.succ b.succ 0 + ∑ c : Fin 3, f a.succ b.succ c.succ) :=
              Finset.sum_congr rfl fun b _ => Fin.sum_univ_succ _
        _ = ∑ b : Fin 3, f a.succ b.succ 0 := by
              simp only [hsss, Finset.sum_const_zero, add_zero]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun (a c : Fin 3) => f a.succ 0 c.succ)]
  rw [hA0, hAs]
  ring

/-- Parseval identity for spin-reversal-invariant trace-1 Hermitian states:
`Re Tr(Q₁ Q₂) = (1 + ⟨corrTriple Q₁, corrTriple Q₂⟩) / 8`. -/
lemma re_trace_mul_eq_one_add_tripleInner {Q₁ Q₂ : Mat8}
    (hH₁ : Q₁.IsHermitian) (hH₂ : Q₂.IsHermitian)
    (htr₁ : Q₁.trace = 1) (htr₂ : Q₂.trace = 1)
    (hfix₁ : spinFlipMat Q₁ = Q₁) :
    ((Q₁ * Q₂).trace).re = (1 + tripleInner (corrTriple Q₁) (corrTriple Q₂)) / 8 := by
  rw [trace_mul_eq_pauli3]
  have him₁ : ∀ a b c : Fin 4, ((Q₁ * pauli3 a b c).trace).im = 0 :=
    fun a b c => trace_mul_im_eq_zero hH₁ (pauli3_isHermitian a b c)
  have him₂ : ∀ a b c : Fin 4, ((Q₂ * pauli3 a b c).trace).im = 0 :=
    fun a b c => trace_mul_im_eq_zero hH₂ (pauli3_isHermitian a b c)
  have hre_mul :
      ((1 / 8 : ℂ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (Q₁ * pauli3 a b c).trace * (Q₂ * pauli3 a b c).trace).re =
      (1 / 8 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        ((Q₁ * pauli3 a b c).trace).re * ((Q₂ * pauli3 a b c).trace).re := by
    have h1 : ((1 / 8 : ℂ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (Q₁ * pauli3 a b c).trace * (Q₂ * pauli3 a b c).trace).re =
        (1 / 8 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (Q₁ * pauli3 a b c).trace * (Q₂ * pauli3 a b c).trace).re := by
      simp [Complex.mul_re]
    rw [h1]
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => re_mul_of_im_zero (him₁ a b c) (him₂ a b c)
  rw [hre_mul]
  let f : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun a b c => ((Q₁ * pauli3 a b c).trace).re * ((Q₂ * pauli3 a b c).trace).re
  have hodd : ∀ a b c : Fin 4, pauliWeight a b c = 1 ∨ pauliWeight a b c = 3 → f a b c = 0 := by
    intro a b c hw
    simp only [f, trace_pauli3_eq_zero_of_odd_weight hH₁ hfix₁ hw, Complex.zero_re, zero_mul]
  have h000 : f 0 0 0 = 1 := by
    simp [f, pauli3_zero, htr₁, htr₂]
  have h00s : ∀ c : Fin 3, f 0 0 c.succ = 0 := fun c =>
    hodd 0 0 c.succ (Or.inl (by simp [pauliWeight, Fin.succ_ne_zero]))
  have h0s0 : ∀ b : Fin 3, f 0 b.succ 0 = 0 := fun b =>
    hodd 0 b.succ 0 (Or.inl (by simp [pauliWeight, Fin.succ_ne_zero]))
  have hs00 : ∀ a : Fin 3, f a.succ 0 0 = 0 := fun a =>
    hodd a.succ 0 0 (Or.inl (by simp [pauliWeight, Fin.succ_ne_zero]))
  have hsss : ∀ a b c : Fin 3, f a.succ b.succ c.succ = 0 := fun a b c =>
    hodd a.succ b.succ c.succ (Or.inr (by simp [pauliWeight, Fin.succ_ne_zero]))
  have hsplit := sum_fin4_three_even_split f h00s h0s0 hs00 hsss
  rw [h000] at hsplit
  change (1 / 8 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c) = _
  rw [hsplit]
  have hAB : ∑ a : Fin 3, ∑ b : Fin 3, f a.succ b.succ 0 = matInner (corrAB Q₁) (corrAB Q₂) := rfl
  have hBC : ∑ b : Fin 3, ∑ c : Fin 3, f 0 b.succ c.succ = matInner (corrBC Q₁) (corrBC Q₂) := rfl
  have hCA : ∑ c : Fin 3, ∑ a : Fin 3, f a.succ 0 c.succ = matInner (corrCA Q₁) (corrCA Q₂) := rfl
  rw [hAB, hBC, hCA]
  dsimp only [tripleInner, corrTriple]
  ring

/-- Regular-tetrahedron Gram matrix `v_i · v_j = 4 δ_{ij} - 1` for orthonormal Kramers pairs. -/
theorem kramersPair_gram_matrix {u : Fin 4 → (Qubit3 → ℂ)}
    (hnorm : ∀ i, star (u i) ⬝ᵥ u i = 1)
    (horth : ∀ i j, i ≠ j → star (u i) ⬝ᵥ u j = 0)
    (horth_flip : ∀ i j, star (u i) ⬝ᵥ spinFlipVec (u j) = 0) (i j : Fin 4) :
    tripleInner (corrTriple (kramersPair (u i))) (corrTriple (kramersPair (u j))) =
      if i = j then 3 else -1 := by
  have hparseval := re_trace_mul_eq_one_add_tripleInner
    (kramersPair_isHermitian (u i)) (kramersPair_isHermitian (u j))
    (kramersPair_trace (hnorm i)) (kramersPair_trace (hnorm j))
    (kramersPair_fixed (u i))
  by_cases hij : i = j
  · subst hij
    rw [trace_kramersPair_mul_self (hnorm i)] at hparseval
    simp only [↓reduceIte]
    have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    rw [hre] at hparseval
    linarith
  · rw [kramersPair_mul_eq_zero_of_orth (horth i j hij) (horth_flip i j),
      Matrix.trace_zero, Complex.zero_re] at hparseval
    simp only [hij, ↓reduceIte]
    linarith

/-! ## 4. Unit Matrix Direction and Mixed-State Necessity Bounds -/

/-- Unit-norm `3 × 3` real matrix pointing along `M` (or `E_{00}` if `M = 0`). -/
noncomputable def unitMatDir (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if frobNorm M = 0 then
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  else
    (1 / frobNorm M) • M

lemma frobNormSq_unitMatDir (M : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNormSq (unitMatDir M) = 1 := by
  unfold unitMatDir
  split_ifs with h0
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [frobNormSq, Fin.sum_univ_three, Matrix.of_apply, h20]
    norm_num
  · rw [frobNormSq_smul, ← frobNorm_sq M]
    field_simp [h0]

lemma frobNorm_unitMatDir (M : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNorm (unitMatDir M) = 1 := by
  rw [frobNorm, frobNormSq_unitMatDir, Real.sqrt_one]

lemma matInner_unitMatDir_self (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matInner (unitMatDir M) M = frobNorm M := by
  unfold unitMatDir
  split_ifs with h0
  · have hsq0 : frobNormSq M = 0 := by
      have := frobNorm_sq M
      rw [h0, zero_pow (by norm_num)] at this
      exact this.symm
    have hM0 : ∀ i j, M i j = 0 := by
      intro i j
      have hle : (M i j) ^ 2 ≤ frobNormSq M := by
        calc
          (M i j) ^ 2 ≤ ∑ j' : Fin 3, (M i j') ^ 2 :=
            Finset.single_le_sum (f := fun j' : Fin 3 => (M i j') ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, (M i' j') ^ 2 :=
            Finset.single_le_sum (f := fun i' : Fin 3 => ∑ j' : Fin 3, (M i' j') ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq_le : (M i j) ^ 2 ≤ 0 := by linarith
      nlinarith [sq_nonneg (M i j)]
    rw [h0]
    simp only [matInner, hM0, mul_zero, Finset.sum_const_zero]
  · rw [matInner_smul_left, matInner_self, ← frobNorm_sq M]
    field_simp [h0]

/-- Abel summation + tetrahedron Gram matrix estimates: given `v : Fin 4 → CorrTriple`
satisfying `v_i · v_j = 4 δ_{ij} - 1` and descending nonnegative weights `w` summing to `1`,
if `t = ∑_i w_i v_i`, then:
1. `tripleNormSq t ≤ 3`, and
2. for any `d : CorrTriple` with `tripleNormSq d = 3` and `tripleInner d (v 0) ≤ √3`,
   we have `tripleInner d t ≤ √3`. -/
private lemma abel_tetrahedron_bounds {v : Fin 4 → CorrTriple} {w : Fin 4 → ℝ}
    (hw_anti : Antitone w) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin 4, w i = 1)
    (hgram : ∀ i j : Fin 4, tripleInner (v i) (v j) = if i = j then 3 else -1)
    (t : CorrTriple)
    (ht : ∀ d : CorrTriple, tripleInner d t = ∑ i : Fin 4, w i * tripleInner d (v i)) :
    tripleNormSq t ≤ 3 ∧
      ∀ d : CorrTriple, tripleNormSq d = 3 → tripleInner d (v 0) ≤ Real.sqrt 3 →
        tripleInner d t ≤ Real.sqrt 3 := by
  let m₀ : CorrTriple := v 0
  let m₁ : CorrTriple := tripleSmul (1 / 2) (tripleAdd (v 0) (v 1))
  let m₂ : CorrTriple := tripleSmul (1 / 3) (tripleAdd (tripleAdd (v 0) (v 1)) (v 2))
  let m₃ : CorrTriple := tripleSmul (1 / 4)
    (tripleAdd (tripleAdd (tripleAdd (v 0) (v 1)) (v 2)) (v 3))
  let c₀ : ℝ := w 0 - w 1
  let c₁ : ℝ := 2 * (w 1 - w 2)
  let c₂ : ℝ := 3 * (w 2 - w 3)
  let c₃ : ℝ := 4 * w 3
  have hc0 : 0 ≤ c₀ := sub_nonneg.mpr (hw_anti (by decide : (0 : Fin 4) ≤ 1))
  have hc1 : 0 ≤ c₁ := by have := hw_anti (by decide : (1 : Fin 4) ≤ 2); dsimp [c₁]; linarith
  have hc2 : 0 ≤ c₂ := by have := hw_anti (by decide : (2 : Fin 4) ≤ 3); dsimp [c₂]; linarith
  have hc3 : 0 ≤ c₃ := by have := hw_nonneg 3; dsimp [c₃]; linarith
  have hc_sum : c₀ + c₁ + c₂ + c₃ = 1 := by
    rw [Fin.sum_univ_four] at hw_sum
    dsimp [c₀, c₁, c₂, c₃]
    linarith
  have habel : ∀ d : CorrTriple,
      tripleInner d t =
        c₀ * tripleInner d m₀ + c₁ * tripleInner d m₁ +
        c₂ * tripleInner d m₂ + c₃ * tripleInner d m₃ := by
    intro d
    rw [ht d, Fin.sum_univ_four]
    simp only [m₀, m₁, m₂, m₃, c₀, c₁, c₂, c₃, tripleInner_smul_right, tripleInner_add_right]
    ring
  -- Compute squared norms of the four prefix means
  have hm0_sq : tripleNormSq m₀ = 3 := by
    simpa [tripleNormSq, m₀] using hgram 0 0
  have hm1_sq : tripleNormSq m₁ = 1 := by
    simp [tripleNormSq, m₁, tripleInner_smul_left, tripleInner_smul_right,
      tripleInner_add_left, tripleInner_add_right, hgram]
    norm_num
  have hm2_sq : tripleNormSq m₂ = 1 / 3 := by
    simp [tripleNormSq, m₂, tripleInner_smul_left, tripleInner_smul_right,
      tripleInner_add_left, tripleInner_add_right, hgram]
    norm_num
  have hm3_sq : tripleNormSq m₃ = 0 := by
    simp [tripleNormSq, m₃, tripleInner_smul_left, tripleInner_smul_right,
      tripleInner_add_left, tripleInner_add_right, hgram]
    norm_num
  -- Bound `d · m_k ≤ √3` for `k = 1, 2, 3` whenever `‖d‖^2 = 3`
  have hbound_le_sqrt3 : ∀ {d m : CorrTriple}, tripleNormSq d = 3 → tripleNormSq m ≤ 1 →
      tripleInner d m ≤ Real.sqrt 3 := by
    intro d m hd hm
    have hcs := tripleInner_sq_le d m
    have hsq : (tripleInner d m) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      nlinarith [tripleNormSq_nonneg m]
    have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith [sq_nonneg (Real.sqrt 3 - tripleInner d m)]
  -- Part 1: `tripleNormSq t ≤ 3`
  have hnorm_t : tripleNormSq t ≤ 3 := by
    have hdm : ∀ m : CorrTriple, tripleNormSq m ≤ 3 →
        tripleInner t m ≤ Real.sqrt (tripleNormSq t) * Real.sqrt 3 := by
      intro m hm
      have hcs := tripleInner_sq_le t m
      have hsq : (tripleInner t m) ^ 2 ≤ (Real.sqrt (tripleNormSq t) * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (tripleNormSq_nonneg t), Real.sq_sqrt (by norm_num)]
        nlinarith [tripleNormSq_nonneg t]
      have hnn : 0 ≤ Real.sqrt (tripleNormSq t) * Real.sqrt 3 :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg (Real.sqrt (tripleNormSq t) * Real.sqrt 3 - tripleInner t m)]
    have h0 := hdm m₀ (by linarith)
    have h1 := hdm m₁ (by linarith)
    have h2 := hdm m₂ (by linarith)
    have h3 := hdm m₃ (by linarith)
    have hcomb : tripleNormSq t ≤ Real.sqrt (tripleNormSq t) * Real.sqrt 3 := by
      calc
        tripleNormSq t = tripleInner t t := rfl
        _ = c₀ * tripleInner t m₀ + c₁ * tripleInner t m₁ +
            c₂ * tripleInner t m₂ + c₃ * tripleInner t m₃ := habel t
        _ ≤ c₀ * (Real.sqrt (tripleNormSq t) * Real.sqrt 3) +
            c₁ * (Real.sqrt (tripleNormSq t) * Real.sqrt 3) +
            c₂ * (Real.sqrt (tripleNormSq t) * Real.sqrt 3) +
            c₃ * (Real.sqrt (tripleNormSq t) * Real.sqrt 3) := by
              nlinarith
        _ = (c₀ + c₁ + c₂ + c₃) * (Real.sqrt (tripleNormSq t) * Real.sqrt 3) := by ring
        _ = Real.sqrt (tripleNormSq t) * Real.sqrt 3 := by rw [hc_sum, one_mul]
    have hsq_rt : (Real.sqrt (tripleNormSq t)) ^ 2 = tripleNormSq t :=
      Real.sq_sqrt (tripleNormSq_nonneg t)
    have hrt_le : Real.sqrt (tripleNormSq t) ≤ Real.sqrt 3 := by
      by_cases ht0 : Real.sqrt (tripleNormSq t) = 0
      · rw [ht0]; exact Real.sqrt_nonneg 3
      · have hpos : 0 < Real.sqrt (tripleNormSq t) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ht0)
        nlinarith
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (tripleNormSq t), Real.sqrt_nonneg 3]
  refine ⟨hnorm_t, ?_⟩
  -- Part 2: directional bound
  intro d hd hd0
  have hd1 : tripleInner d m₁ ≤ Real.sqrt 3 := hbound_le_sqrt3 hd (by linarith)
  have hd2 : tripleInner d m₂ ≤ Real.sqrt 3 := hbound_le_sqrt3 hd (by linarith)
  have hd3 : tripleInner d m₃ ≤ Real.sqrt 3 := hbound_le_sqrt3 hd (by linarith)
  calc
    tripleInner d t
        = c₀ * tripleInner d m₀ + c₁ * tripleInner d m₁ +
          c₂ * tripleInner d m₂ + c₃ * tripleInner d m₃ := habel d
    _ ≤ c₀ * Real.sqrt 3 + c₁ * Real.sqrt 3 + c₂ * Real.sqrt 3 + c₃ * Real.sqrt 3 := by
          nlinarith
    _ = (c₀ + c₁ + c₂ + c₃) * Real.sqrt 3 := by ring
    _ = Real.sqrt 3 := by rw [hc_sum, one_mul]

/-- Mixed-state necessity core: for EVERY three-qubit density matrix `ρ`,
`‖T_{AB}‖_F^2 + ‖T_{BC}‖_F^2 + ‖T_{CA}‖_F^2 ≤ 3` and
`‖T_{AB}‖_F + ‖T_{CA}‖_F - ‖T_{BC}‖_F ≤ √3`. -/
theorem mixedState_sq_and_signed_AB_CA_sub_BC {ρ : Mat8} (hρ : IsDensityMatrix ρ) :
    frobNormSq (corrAB ρ) + frobNormSq (corrBC ρ) + frobNormSq (corrCA ρ) ≤ 3 ∧
      frobNorm (corrAB ρ) + frobNorm (corrCA ρ) - frobNorm (corrBC ρ) ≤ Real.sqrt 3 := by
  let τ := spinFlipSymm ρ
  have hτ_dm : IsDensityMatrix τ := spinFlipSymm_isDensityMatrix hρ
  have hτ_fix : spinFlipMat τ = τ := spinFlipSymm_fixed ρ
  have hcorr_eq : corrTriple τ = corrTriple ρ := by
    simp only [corrTriple, τ, corrAB_spinFlipSymm hρ.1.isHermitian,
      corrBC_spinFlipSymm hρ.1.isHermitian, corrCA_spinFlipSymm hρ.1.isHermitian]
  obtain ⟨u, w, hw_anti, hw_nonneg, hw_sum, hu_norm, hu_orth, hu_flip, hτ_decomp⟩ :=
    exists_kramers_decomposition hτ_dm hτ_fix
  let v : Fin 4 → CorrTriple := fun i => corrTriple (kramersPair (u i))
  have hgram : ∀ i j : Fin 4, tripleInner (v i) (v j) = if i = j then 3 else -1 :=
    kramersPair_gram_matrix hu_norm hu_orth hu_flip
  have ht_lin : ∀ d : CorrTriple,
      tripleInner d (corrTriple τ) = ∑ i : Fin 4, w i * tripleInner d (v i) := by
    intro d
    have hAB : corrAB τ = ∑ i : Fin 4, w i • corrAB (kramersPair (u i)) := by
      rw [hτ_decomp]
      ext a b
      simp only [corrAB, Matrix.of_apply, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
        Matrix.trace_smul, Complex.re_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hBC : corrBC τ = ∑ i : Fin 4, w i • corrBC (kramersPair (u i)) := by
      rw [hτ_decomp]
      ext a b
      simp only [corrBC, Matrix.of_apply, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
        Matrix.trace_smul, Complex.re_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hCA : corrCA τ = ∑ i : Fin 4, w i • corrCA (kramersPair (u i)) := by
      rw [hτ_decomp]
      ext a b
      simp only [corrCA, Matrix.of_apply, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
        Matrix.trace_smul, Complex.re_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hinner_sum : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ),
        matInner A (∑ i : Fin 4, w i • B i) = ∑ i : Fin 4, w i * matInner A (B i) := by
      intro A B
      simp only [Fin.sum_univ_four, matInner_add_right, matInner_smul_right]
    simp only [tripleInner, corrTriple, v, hAB, hBC, hCA, hinner_sum]
    simp only [Fin.sum_univ_four]
    ring
  obtain ⟨hnorm_τ, hdir_τ⟩ := abel_tetrahedron_bounds hw_anti hw_nonneg hw_sum hgram
    (corrTriple τ) ht_lin
  constructor
  · rw [hcorr_eq, tripleNormSq_eq_frobNormSq] at hnorm_τ
    exact hnorm_τ
  · -- Construct the directional vector `d = (d_AB, -d_BC^(1), d_CA)`
    let dAB := unitMatDir (corrAB τ)
    let dBC := -(unitMatDir (corrBC (pureState (u 0))))
    let dCA := unitMatDir (corrCA τ)
    let d : CorrTriple := (dAB, dBC, dCA)
    have hd_norm : tripleNormSq d = 3 := by
      rw [tripleNormSq_eq_frobNormSq]
      have h1 : frobNormSq dAB = 1 := frobNormSq_unitMatDir _
      have h2 : frobNormSq dBC = 1 := by
        simpa [dBC, frobNormSq] using frobNormSq_unitMatDir (corrBC (pureState (u 0)))
      have h3 : frobNormSq dCA = 1 := frobNormSq_unitMatDir _
      dsimp [d]
      linarith
    have hd_v0 : tripleInner d (v 0) ≤ Real.sqrt 3 := by
      have hv0 : v 0 = corrTriple (pureState (u 0)) := by
        simp only [v, corrTriple, corrAB_kramersPair, corrBC_kramersPair, corrCA_kramersPair]
      rw [hv0]
      have h1 : matInner dAB (corrAB (pureState (u 0))) ≤ frobNorm (corrAB (pureState (u 0))) := by
        have := matInner_le_frobNorm_mul dAB (corrAB (pureState (u 0)))
        rwa [frobNorm_unitMatDir, one_mul] at this
      have h2 : matInner dBC (corrBC (pureState (u 0))) = -frobNorm (corrBC (pureState (u 0))) := by
        simp only [dBC, matInner_neg_left, matInner_unitMatDir_self]
      have h3 : matInner dCA (corrCA (pureState (u 0))) ≤ frobNorm (corrCA (pureState (u 0))) := by
        have := matInner_le_frobNorm_mul dCA (corrCA (pureState (u 0)))
        rwa [frobNorm_unitMatDir, one_mul] at this
      have hpure := pureState_signed_AB_CA_sub_BC (hu_norm 0)
      dsimp only [tripleInner, d, corrTriple]
      linarith
    have hdt_le : tripleInner d (corrTriple τ) ≤ Real.sqrt 3 := hdir_τ d hd_norm hd_v0
    have hdt_ge : frobNorm (corrAB τ) + frobNorm (corrCA τ) - frobNorm (corrBC τ) ≤
        tripleInner d (corrTriple τ) := by
      have h1 : matInner dAB (corrAB τ) = frobNorm (corrAB τ) := matInner_unitMatDir_self _
      have h2 : -frobNorm (corrBC τ) ≤ matInner dBC (corrBC τ) := by
        have h := neg_frobNorm_mul_le_matInner dBC (corrBC τ)
        have hdBC_norm : frobNorm dBC = 1 := by
          rw [frobNorm]
          simpa [dBC, frobNormSq] using congrArg Real.sqrt
            (frobNormSq_unitMatDir (corrBC (pureState (u 0))))
        rwa [hdBC_norm, one_mul] at h
      have h3 : matInner dCA (corrCA τ) = frobNorm (corrCA τ) := matInner_unitMatDir_self _
      dsimp only [tripleInner, d, corrTriple]
      linarith
    have hAB_eq : corrAB τ = corrAB ρ := corrAB_spinFlipSymm hρ.1.isHermitian
    have hBC_eq : corrBC τ = corrBC ρ := corrBC_spinFlipSymm hρ.1.isHermitian
    have hCA_eq : corrCA τ = corrCA ρ := corrCA_spinFlipSymm hρ.1.isHermitian
    rw [hAB_eq, hBC_eq, hCA_eq] at hdt_ge
    exact le_trans hdt_ge hdt_le

/-- **Necessity of Theorem 1**: every three-qubit density matrix `ρ` satisfies all seven
inequalities characterizing the two-body sector-length region. -/
theorem mixedState_necessity {ρ : Mat8} (hρ : IsDensityMatrix ρ) :
    let (a, b, c) := sectorLengths ρ
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 ∧
      a + b - c ≤ Real.sqrt 3 ∧
      a + c - b ≤ Real.sqrt 3 ∧
      b + c - a ≤ Real.sqrt 3 := by
  have h1 := mixedState_sq_and_signed_AB_CA_sub_BC hρ
  have h2 := (mixedState_sq_and_signed_AB_CA_sub_BC (permuteCyclic_isDensityMatrix hρ)).2
  rw [corrAB_permuteCyclic, corrCA_permuteCyclic, corrBC_permuteCyclic] at h2
  have h3 := (mixedState_sq_and_signed_AB_CA_sub_BC
    (permuteCyclic_isDensityMatrix (permuteCyclic_isDensityMatrix hρ))).2
  rw [corrAB_permuteCyclic, corrCA_permuteCyclic, corrBC_permuteCyclic,
    corrCA_permuteCyclic, corrBC_permuteCyclic, corrAB_permuteCyclic] at h3
  dsimp only [sectorLengths]
  refine ⟨frobNorm_nonneg _, frobNorm_nonneg _, frobNorm_nonneg _, ?_, ?_, h1.2, ?_⟩
  · rw [frobNorm_sq, frobNorm_sq, frobNorm_sq]
    exact h1.1
  · linarith
  · linarith

end ShravanMorelli
