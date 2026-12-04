import OMAStatements.S_mo_468831

open Matrix MvPolynomial OMA.S_mo_468831

private lemma rank_factor_mo468831 {K ι κ : Type*} [Field K] (F : ι → κ → K)
    (h : ∀ i i' j j', F i j * F i' j' = F i j' * F i' j) :
    ∃ b : ι → K, ∃ d : κ → K, ∀ i j, F i j = b i * d j := by
  classical
  by_cases hn : ∃ i j, F i j ≠ 0
  · obtain ⟨i₀, j₀, h₀⟩ := hn
    refine ⟨fun i => F i j₀, fun j => F i₀ j / F i₀ j₀, fun i j => ?_⟩
    rw [← mul_div_assoc, eq_div_iff h₀]
    exact h i i₀ j j₀
  · push Not at hn
    exact ⟨fun _ => 0, fun _ => 0, fun i j => by simpa using hn i j⟩

private lemma mem_zeroLocus_mo468831 {K : Type*} [Field K] {r s : ℕ}
    (A : Matrix (Position r s) (Position r s) K) (x : Variables r s → K) :
    let P : Matrix (Position r s) (Position r s) K := fun i j => x (.inl (i, j))
    let Q : Matrix (Position r s) (Position r s) K := fun i j => x (.inr (i, j))
    let F := flatten (Q * A * P)
    x ∈ zeroLocus K (Ideal.span (equations A)) ↔
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ i i' j j', F i j * F i' j' = F i j' * F i' j := by
  let P : Matrix (Position r s) (Position r s) K := fun i j => x (.inl (i, j))
  let Q : Matrix (Position r s) (Position r s) K := fun i j => x (.inr (i, j))
  let Xp : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
    fun i j => X (.inl (i, j))
  let Xq : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
    fun i j => X (.inr (i, j))
  let e := (aeval (R := K) x).toRingHom.mapMatrix (m := Position r s)
  have hP : e Xp = P := Matrix.ext fun i j => aeval_X x (.inl (i, j))
  have hQ : e Xq = Q := Matrix.ext fun i j => aeval_X x (.inr (i, j))
  have hA : e (A.map C) = A := Matrix.ext fun i j => by
    change aeval x (C (A i j)) = A i j
    simp
  have hPQ (i j) : aeval x ((Xp * Xq - 1) i j) = (P * Q - 1) i j := by
    change (e (Xp * Xq - 1)) i j = _
    rw [map_sub, map_mul, map_one, hP, hQ]
  have hQP (i j) : aeval x ((Xq * Xp - 1) i j) = (Q * P - 1) i j := by
    change (e (Xq * Xp - 1)) i j = _
    rw [map_sub, map_mul, map_one, hP, hQ]
  let Fp := flatten (Xq * A.map C * Xp)
  let F := flatten (Q * A * P)
  have hF (i j) : aeval x (Fp i j) = F i j := by
    change flatten (e (Xq * A.map C * Xp)) i j = _
    rw [map_mul, map_mul, hP, hQ, hA]
  have hMinor (i i' j j') :
      aeval x (Fp i j * Fp i' j' - Fp i j' * Fp i' j) = F i j * F i' j' - F i j' * F i' j := by
    simp only [map_sub, map_mul, hF]
  change x ∈ zeroLocus K (Ideal.span (equations A)) ↔
    P * Q = 1 ∧ Q * P = 1 ∧ ∀ i i' j j', F i j * F i' j' = F i j' * F i' j
  rw [zeroLocus_span]
  change (∀ p : MvPolynomial (Variables r s) K,
    ((∃ i j, p = (Xp * Xq - 1) i j) ∨ (∃ i j, p = (Xq * Xp - 1) i j) ∨
    ∃ i i' j j', p = Fp i j * Fp i' j' - Fp i j' * Fp i' j) → aeval x p = 0) ↔ _
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_, fun i i' j j' => ?_⟩
    · have h' := h _ (Or.inl ⟨i, j, rfl⟩)
      rw [hPQ, Matrix.sub_apply] at h'
      exact sub_eq_zero.mp h'
    · have h' := h _ (Or.inr (Or.inl ⟨i, j, rfl⟩))
      rw [hQP, Matrix.sub_apply] at h'
      exact sub_eq_zero.mp h'
    · have h' := h _ (Or.inr (Or.inr ⟨i, i', j, j', rfl⟩))
      rw [hMinor] at h'
      exact sub_eq_zero.mp h'
  · rintro ⟨hpq, hqp, hminor⟩ p (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, i', j, j', rfl⟩)
    · rw [hPQ, hpq, sub_self]
      rfl
    · rw [hQP, hqp, sub_self]
      rfl
    · rw [hMinor, hminor, sub_self]

private lemma splits_iff_mo468831 {K : Type*} [Field K] {r s : ℕ}
    (A : Matrix (Position r s) (Position r s) K) :
    (∃ P : (Matrix (Position r s) (Position r s) K)ˣ,
      ∃ B : Matrix (Fin r) (Fin r) K, ∃ D : Matrix (Fin s) (Fin s) K,
        ∀ i j, flatten ((↑P⁻¹ : Matrix _ _ K) * A * (↑P : Matrix _ _ K)) i j =
          B i.1 i.2 * D j.1 j.2) ↔ (zeroLocus K (Ideal.span (equations A))).Nonempty := by
  constructor
  · rintro ⟨P, B, D, h⟩
    let x : Variables r s → K := Sum.elim (fun ij => (P : Matrix _ _ K) ij.1 ij.2)
      (fun ij => (↑P⁻¹ : Matrix _ _ K) ij.1 ij.2)
    refine ⟨x, (mem_zeroLocus_mo468831 A x).2 ⟨P.val_inv, P.inv_val, ?_⟩⟩
    intro i i' j j'
    let F := flatten ((↑P⁻¹ : Matrix _ _ K) * A * (↑P : Matrix _ _ K))
    change F i j * F i' j' = F i j' * F i' j
    simp only [F, h]
    ring
  · rintro ⟨x, hx⟩
    let P : Matrix (Position r s) (Position r s) K := fun i j => x (.inl (i, j))
    let Q : Matrix (Position r s) (Position r s) K := fun i j => x (.inr (i, j))
    obtain ⟨hpq, hqp, hminor⟩ := (mem_zeroLocus_mo468831 A x).1 hx
    let U : (Matrix (Position r s) (Position r s) K)ˣ := ⟨P, Q, hpq, hqp⟩
    obtain ⟨b, d, hbd⟩ := rank_factor_mo468831 (flatten (Q * A * P)) hminor
    exact ⟨U, fun i j => b (i, j), fun i j => d (i, j), hbd⟩

private lemma zeroLocus_nonempty_mo468831 {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) : (zeroLocus K I).Nonempty ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    simpa [zeroLocus_top] using hx
  · intro hI
    obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
    exact ⟨x, mem_zeroLocus_iff.mpr fun p hp =>
      (mem_vanishingIdeal_singleton_iff x p).mp (hIJ hp)⟩

theorem OMA.solution : type_of% @OMA.S_mo_468831.main := by
  intro K _ n A r s e _ _
  dsimp only
  refine ⟨splits_iff_mo468831 _, ?_⟩
  intro hK
  exact (splits_iff_mo468831 _).trans (zeroLocus_nonempty_mo468831 _)
