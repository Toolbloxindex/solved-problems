import OMAStatements.S_mo_132400

namespace OMA.Mo132400

open IsLocalRing Polynomial
open scoped BigOperators

theorem unit_of_residue {R : Type*} [CommRing R] [IsLocalRing R] {x : R}
    (h : residue R x ≠ 0) : IsUnit x := by
  by_contra hn
  exact h ((residue_eq_zero_iff x).2 ((mem_maximalIdeal x).2 hn))

theorem eval_residue {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R[X]) (x : R) :
    (f.map φ).eval (φ x) = φ (f.eval x) := by
  rw [eval_map, eval₂_at_apply]

theorem eval_add_remainder {R : Type*} [CommRing R] (f : R[X]) (x t : R) :
    ∃ c : R, f.eval (x + t) = f.eval x + f.derivative.eval x * t + t ^ 2 * c := by
  let F : R[X] := taylor x f - (C (f.eval x) + C (f.derivative.eval x) * X)
  have hF : X ^ 2 ∣ F := by
    rw [X_pow_dvd_iff]
    intro k hk
    interval_cases k <;> simp [F, taylor_coeff_zero, taylor_coeff_one]
  obtain ⟨g, hg⟩ := hF
  refine ⟨g.eval t, ?_⟩
  have he := congrArg (eval t) hg
  simp only [F, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, taylor_eval] at he
  rw [add_comm t x] at he
  exact sub_eq_iff_eq_add.mp he |>.trans (add_comm _ _)

theorem lift_root {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (f : R[X]) (a : ResidueField R)
    (ha : (f.map (residue R)).eval a = 0)
    (hd : (f.map (residue R)).derivative.eval a ≠ 0) :
    ∃ b : R, residue R b = a ∧ f.IsRoot b := by
  classical
  let I := maximalIdeal R
  let A (n : ℕ) := {x : R // residue R x = a ∧ f.eval x ∈ I ^ (n + 1)}
  obtain ⟨a₀, ha₀⟩ := residue_surjective (R := R) a
  have base : A 0 := by
    refine ⟨a₀, ha₀, ?_⟩
    rw [Nat.zero_add, pow_one]
    exact (residue_eq_zero_iff _).1 (by rw [← eval_residue, ha₀, ha])
  have step (n : ℕ) (u : A n) : ∃ v : A (n + 1), u.val - v.val ∈ I ^ (n + 1) := by
    let x := u.val
    have hx : residue R x = a := u.property.1
    have hf : f.eval x ∈ I ^ (n + 1) := u.property.2
    have hu : IsUnit (f.derivative.eval x) := by
      apply unit_of_residue
      rwa [← eval_residue, ← derivative_map, hx]
    let d := hu.unit
    let t : R := -(f.eval x) * (↑(d⁻¹) : R)
    have ht : t ∈ I ^ (n + 1) :=
      (I ^ (n + 1)).mul_mem_right _ ((I ^ (n + 1)).neg_mem hf)
    have hdi : (d : R) * (↑(d⁻¹) : R) = 1 :=
      congrArg (fun z : Rˣ => (z : R)) (mul_inv_cancel d)
    have hcancel : f.eval x + f.derivative.eval x * t = 0 := by
      calc
        _ = f.eval x - f.eval x * ((d : R) * (↑(d⁻¹) : R)) := by
          rw [hu.unit_spec]
          dsimp [t, d]
          ring
        _ = 0 := by rw [hdi, mul_one, sub_self]
    have htI : t ∈ I := by
      rw [← pow_one I]
      exact Ideal.pow_le_pow_right (by omega : 1 ≤ n + 1) ht
    have hsq : t ^ 2 ∈ I ^ (n + 1 + 1) := by
      apply Ideal.pow_le_pow_right (by omega : n + 1 + 1 ≤ (n + 1) + (n + 1))
      rw [pow_add, pow_two]
      exact Ideal.mul_mem_mul ht ht
    have hy : f.eval (x + t) ∈ I ^ (n + 1 + 1) := by
      obtain ⟨c, hc⟩ := eval_add_remainder f x t
      rw [hc, hcancel, zero_add]
      exact (I ^ (n + 1 + 1)).mul_mem_right c hsq
    refine ⟨⟨x + t, ?_, hy⟩, ?_⟩
    · rw [map_add, hx, (residue_eq_zero_iff t).2 htI, add_zero]
    · change x - (x + t) ∈ I ^ (n + 1)
      rw [show x - (x + t) = -t by ring]
      exact (I ^ (n + 1)).neg_mem ht
  let v : (n : ℕ) → A n := Nat.rec base (fun n u => (step n u).choose)
  let s (n : ℕ) := (v n).val
  have hsucc (n : ℕ) : s n - s (n + 1) ∈ I ^ (n + 1) :=
    (step n (v n)).choose_spec
  have hcauchy {m n : ℕ} (hmn : m ≤ n) : s m - s n ∈ I ^ m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      rw [show s m - s (n + 1) = (s m - s n) + (s n - s (n + 1)) by ring]
      exact (I ^ m).add_mem ih (Ideal.pow_le_pow_right (by omega : m ≤ n + 1) (hsucc n))
  have hsmul (J : Ideal R) : J • (⊤ : Submodule R R) = J := by
    simp
  obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := I) s (by
    intro m n h
    rw [SModEq.sub_mem, hsmul]
    exact hcauchy h)
  have hlimit (n : ℕ) : s n - b ∈ I ^ n := by
    simpa only [SModEq.sub_mem, hsmul] using hb n
  refine ⟨b, ?_, ?_⟩
  · have h : residue R (s 1) = residue R b :=
      Ideal.Quotient.eq.mpr (by simpa only [pow_one] using hlimit 1)
    exact h.symm.trans (v 1).property.1
  · change f.eval b = 0
    apply IsHausdorff.haus' (I := I)
    intro n
    rw [SModEq.sub_mem, hsmul, sub_zero]
    let φ := Ideal.Quotient.mk (I ^ n)
    have heq : φ (s n) = φ b := Ideal.Quotient.eq.mpr (hlimit n)
    have hz : φ (f.eval (s n)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_le_pow_right (Nat.le_succ n) (v n).property.2)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change φ (f.eval b) = 0
    rw [← eval_residue, ← heq, eval_residue, hz]

theorem map_aeval_matrix {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (A : Matrix (Fin n) (Fin n) R) (f : R[X]) :
    φ.mapMatrix (aeval A f) = aeval (φ.mapMatrix A) (f.map φ) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext x i j
  by_cases e : i = j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, e]

theorem upper_mul_apply_diag {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · simp

theorem aeval_prod_upper {R : Type*} [CommRing R] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) R) (hU : U.IsUpperTriangular)
    (s : Finset (Fin n)) :
    let V := aeval U (∏ j ∈ s, (X - C (U j j)))
    V.IsUpperTriangular ∧ ∀ i, V i i = ∏ j ∈ s, (U i i - U j j) := by
  dsimp only
  have hfactor (j : Fin n) :
      aeval U (X - C (U j j)) = U - Matrix.diagonal (fun _ => U j j) := by
    simp [Matrix.algebraMap_eq_diagonal]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one]
    constructor
    · intro i j h
      exact Matrix.one_apply_ne (ne_of_gt h)
    · intro i
      exact Matrix.one_apply_eq i
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, map_mul, hfactor]
    have hT : (U - Matrix.diagonal (fun _ => U j j)).IsUpperTriangular := by
      intro i k h
      change k < i at h
      rw [Matrix.sub_apply, hU h, Matrix.diagonal_apply_ne _ (ne_of_gt h), sub_zero]
    refine ⟨Matrix.BlockTriangular.mul hT ih.1, ?_⟩
    intro i
    rw [upper_mul_apply_diag hT ih.1, ih.2, Finset.prod_insert hj,
      Matrix.sub_apply, Matrix.diagonal_apply_eq]

theorem matrix_unit_of_residue {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (h : ((residue R).mapMatrix A).det ≠ 0) :
    IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).2
  apply unit_of_residue
  rwa [RingHom.map_det]

theorem diagonalize {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (U : Matrix (Fin n) (Fin n) (ResidueField R))
    (hA : (residue R).mapMatrix A = U) (hU : U.IsUpperTriangular)
    (hinj : Function.Injective fun i => U i i) :
    ∃ (Q : (Matrix (Fin n) (Fin n) R)ˣ) (r : Fin n → R),
      A = Q.val * Matrix.diagonal r * (Q⁻¹).val := by
  classical
  let ρ := residue R
  let f := A.charpoly
  let G (i : Fin n) : (ResidueField R)[X] := X - C (U i i)
  let gbar (i : Fin n) := ∏ j ∈ Finset.univ.erase i, G j
  have hfmap (i : Fin n) : f.map ρ = G i * gbar i := by
    calc
      _ = U.charpoly := by
        change A.charpoly.map (residue R) = U.charpoly
        rw [← Matrix.charpoly_map]
        exact congrArg Matrix.charpoly hA
      _ = _ := by
        rw [U.charpoly_of_isUpperTriangular hU]
        exact (Finset.mul_prod_erase Finset.univ G (Finset.mem_univ i)).symm
  have hdiff {i j : Fin n} (h : i ≠ j) : U i i - U j j ≠ 0 :=
    sub_ne_zero.mpr (fun e => h (hinj e))
  have hprod (i : Fin n) :
      ∏ j ∈ Finset.univ.erase i, (U i i - U j j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact hdiff (Finset.ne_of_mem_erase hj).symm
  have hlift (i : Fin n) : ∃ r : R, ρ r = U i i ∧ f.IsRoot r := by
    apply lift_root
    · rw [hfmap i]
      simp [G]
    · rw [hfmap i, derivative_mul, eval_add, eval_mul, eval_mul]
      simpa [G, gbar, eval_prod] using hprod i
  choose r hr hroot using hlift
  choose g hg using fun i => dvd_iff_isRoot.mpr (hroot i)
  have hgmap (i : Fin n) : (g i).map ρ = gbar i := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (U i i))
    have he := congrArg (Polynomial.map ρ) (hg i)
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, hr i, hfmap i, G] using he.symm
  let B (i : Fin n) := aeval A (g i)
  have hEigen (i : Fin n) :
      A * B i = Matrix.diagonal (fun _ => r i) * B i := by
    have hc := Matrix.aeval_self_charpoly A
    change aeval A f = 0 at hc
    rw [hg i, map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero] at hc
    rw [Matrix.algebraMap_eq_diagonal] at hc
    exact hc
  let V : Matrix (Fin n) (Fin n) R := fun i j => B j i j
  have hV : A * V = V * Matrix.diagonal r := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (A * B j) i j = B j i j * r j
    rw [hEigen, Matrix.diagonal_mul, mul_comm]
  have hVmap (i j : Fin n) : (ρ.mapMatrix V) i j = aeval U (gbar j) i j := by
    have h := map_aeval_matrix ρ A (g j)
    rw [hA, hgmap] at h
    exact congrArg (fun M => M i j) h
  have hupper : (ρ.mapMatrix V).IsUpperTriangular := by
    intro i j h
    rw [hVmap]
    exact (aeval_prod_upper U hU _).1 h
  have hdet : (ρ.mapMatrix V).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [hVmap, (aeval_prod_upper U hU (Finset.univ.erase i)).2 i]
    exact hprod i
  have hu := matrix_unit_of_residue V hdet
  let Q := hu.unit
  have hQ : Q.val = V := hu.unit_spec
  have hQi : V * (Q⁻¹).val = 1 := by
    rw [← hQ]
    exact congrArg Units.val (mul_inv_cancel Q)
  refine ⟨Q, r, ?_⟩
  calc
    A = (A * V) * (Q⁻¹).val := by rw [mul_assoc, hQi, mul_one]
    _ = Q.val * Matrix.diagonal r * (Q⁻¹).val := by rw [hV, hQ]

end OMA.Mo132400

open IsLocalRing OMA.Mo132400

theorem OMA.solution : type_of% @OMA.S_mo_132400.main := by
  classical
  intro R _ _ _ _ _ n M _ h
  obtain ⟨P, U, hU, hinj, hres⟩ := h
  let ρ := residue R
  let L : Matrix (Fin n) (Fin n) R :=
    fun i j => (residue_surjective (P.val i j)).choose
  have hL : ρ.mapMatrix L = P.val := by
    ext i j
    exact (residue_surjective (P.val i j)).choose_spec
  have hLunit : IsUnit L := by
    apply matrix_unit_of_residue
    rw [hL]
    exact ((Matrix.isUnit_iff_isUnit_det P.val).1 P.isUnit).ne_zero
  let B := hLunit.unit
  have hB : ρ.mapMatrix B.val = P.val := by
    rw [hLunit.unit_spec]
    exact hL
  have hBi : ρ.mapMatrix (B⁻¹).val = (P⁻¹).val := by
    have hu : Units.map ρ.mapMatrix.toMonoidHom B = P := Units.ext hB
    exact congrArg (fun p => (p⁻¹).val) hu
  let A := (B⁻¹).val * M.val * B.val
  have hA : ρ.mapMatrix A = U := by
    change ρ.mapMatrix ((B⁻¹).val * M.val * B.val) = U
    rw [map_mul, map_mul, hB, hBi, hres]
    have hP : (P⁻¹).val * P.val = 1 := congrArg Units.val (inv_mul_cancel P)
    calc
      _ = ((P⁻¹).val * P.val) * U * ((P⁻¹).val * P.val) := by
        simp only [mul_assoc]
      _ = U := by rw [hP, one_mul, mul_one]
  obtain ⟨Q, r, hQ⟩ := diagonalize A U hA hU hinj
  have hcancel : B.val * (B⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel B)
  refine ⟨B * Q, r, ?_⟩
  calc
    M.val = B.val * A * (B⁻¹).val := by
      have h' : B.val * A * (B⁻¹).val =
          (B.val * (B⁻¹).val) * M.val * (B.val * (B⁻¹).val) := by
        simp only [A, mul_assoc]
      rw [h', hcancel, one_mul, mul_one]
    _ = (B * Q).val * Matrix.diagonal r * ((B * Q)⁻¹).val := by
      rw [hQ]
      change B.val * (Q.val * Matrix.diagonal r * (Q⁻¹).val) * (B⁻¹).val =
        (B.val * Q.val) * Matrix.diagonal r * ((Q⁻¹).val * (B⁻¹).val)
      simp only [mul_assoc]
