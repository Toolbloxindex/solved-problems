import OMAStatements.S_mo_245140

namespace OMA.S_mo_245140
open Matrix Fin.NatCast

theorem weightedPower {d : ℕ} [NeZero d] (w : Fin d → ℂ) (k : ℕ) (i j : Fin d) :
    (weighted w ^ k) i j = if i = j + (k : Fin d) then arcWeight w j k else 0 := by
  induction k generalizing i j with
  | zero =>
    simp [Matrix.one_apply, arcWeight]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [arcWeight, Finset.prod_range_succ, weighted, ite_mul, zero_mul,
      Nat.cast_succ, ← add_assoc]
    split <;> simp [mul_comm, *]

theorem weightedCycle {d : ℕ} [NeZero d] (w : Fin d → ℂ) :
    weighted w ^ d = (∏ i, w i) • (1 : Mat d d) := by
  ext i j
  rw [weightedPower, Fin.natCast_self, add_zero, Matrix.smul_apply, Matrix.one_apply]
  have hw : arcWeight w j d = ∏ i, w i := by
    rw [← Equiv.prod_comp (Equiv.addLeft j) w]
    unfold arcWeight
    rw [← Fin.prod_univ_eq_prod_range (fun t : ℕ => w (j + (t : Fin d))) d]
    refine Finset.prod_congr rfl fun t _ => ?_
    have ht : ((t.val : ℕ) : Fin d) = t := by
      apply Fin.ext
      rw [Fin.val_natCast, Nat.mod_eq_of_lt t.isLt]
    rw [ht]
    rfl
  rw [hw]
  split <;> simp [*]

theorem shiftPowerClosed {m : ℕ} [NeZero m] (n : ℕ) (w : Fin m → ℂ) :
    (weighted w ^ n) ^ (m / m.gcd n) =
      (∏ i, w i) ^ (n / m.gcd n) • (1 : Mat m m) := by
  have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hexp : n * (m / m.gcd n) = m * (n / m.gcd n) := by
    calc
      _ = (m.gcd n * (n / m.gcd n)) * (m / m.gcd n) :=
        congrArg (· * (m / m.gcd n)) hn.symm
      _ = (m.gcd n * (m / m.gcd n)) * (n / m.gcd n) := by ac_rfl
      _ = _ := congrArg (· * (n / m.gcd n)) hm
  rw [← pow_mul, hexp, pow_mul, weightedCycle, smul_pow, one_pow]

theorem shiftNoReturn {m : ℕ} [NeZero m] (n j : ℕ)
    (hj : j < m / m.gcd n) (hj0 : j ≠ 0) : ((n * j : ℕ) : Fin m) ≠ 0 := by
  intro hc
  have hdvd : m ∣ n * j := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Fin.val_natCast, Fin.val_zero] using congrArg Fin.val hc
  have hg := Nat.gcd_pos_of_pos_left n (NeZero.pos m)
  have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  obtain ⟨k, hk⟩ := hdvd
  have hd : m / m.gcd n ∣ (n / m.gcd n) * j := by
    use k
    apply Nat.eq_of_mul_eq_mul_left hg
    simpa only [← mul_assoc, hm, hn] using hk
  have hdiv := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left hd
  exact (not_le_of_gt hj) (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdiv)

theorem shiftGeometric {m : ℕ} (C : Mat m m) (b : ℂ) (h : ℕ) :
    (∑ j ∈ Finset.range h, b ^ (h - 1 - j) • C ^ j) * (C - b • 1) =
      C ^ h - b ^ h • 1 := by
  have hc : Commute C (b • (1 : Mat m m)) := (Commute.one_right C).smul_right b
  simpa only [smul_pow, one_pow, mul_smul_comm, mul_one] using hc.geom_sum₂_mul h

theorem shiftResolve {m : ℕ} (C : Mat m m) (b c : ℂ) (h : ℕ)
    (hh : C ^ h = c • 1) (hne : c - b ^ h ≠ 0) :
    resolventPoly C b c h * (C - b • 1) = 1 := by
  rw [resolventPoly, smul_mul_assoc, shiftGeometric, hh, ← sub_smul, inv_smul_smul₀ hne]

theorem shiftSpectrum {m : ℕ} [NeZero m] (n : ℕ) (w : Fin m → ℂ) (b : ℂ) :
    let C := weighted w ^ n
    let h := m / m.gcd n
    let c := (∏ i, w i) ^ (n / m.gcd n)
    IsUnit (C - b • 1).det ↔ c - b ^ h ≠ 0 := by
  dsimp only
  let C := weighted w ^ n
  let h := m / m.gcd n
  let c := (∏ i, w i) ^ (n / m.gcd n)
  let D := C - b • 1
  change IsUnit D.det ↔ c - b ^ h ≠ 0
  have hc : C ^ h = c • 1 := shiftPowerClosed n w
  have hh : 0 < h := Nat.div_gcd_pos_of_pos_left n (NeZero.pos m)
  constructor
  · intro hu heq
    by_cases hb : b = 0
    · have hcz : c = 0 := by simpa [hb, zero_pow hh.ne'] using heq
      have hD : D = C := by simp [D, hb]
      have hU := (isUnit_iff_isUnit_det D).mpr hu
      have hZ := hU.pow h
      rw [hD, hc, hcz, zero_smul] at hZ
      exact not_isUnit_zero hZ
    · let Q : Mat m m := ∑ j ∈ Finset.range h, b ^ (h - 1 - j) • C ^ j
      have hQD : Q * D = 0 := by
        change Q * (C - b • 1) = 0
        dsimp only [Q]
        rw [shiftGeometric, hc, ← sub_smul, heq, zero_smul]
      have hQ : Q = 0 := by
        calc
          Q = (Q * D) * D⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv D hu, mul_one]
          _ = 0 := by rw [hQD, zero_mul]
      have hQ00 : Q 0 0 = b ^ (h - 1) := by
        simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          change b ^ (h - 1 - j) * ((weighted w ^ n) ^ j) 0 0 = 0
          rw [← pow_mul, weightedPower, zero_add, if_neg, mul_zero]
          exact Ne.symm (shiftNoReturn n j (Finset.mem_range.mp hj) hj0)
        · exact fun hz => (hz (Finset.mem_range.mpr hh)).elim
      rw [hQ, Matrix.zero_apply] at hQ00
      exact pow_ne_zero _ hb hQ00.symm
  · intro hne
    have H := congrArg Matrix.det (shiftResolve C b c h hc hne)
    change (resolventPoly C b c h * D).det = (1 : Mat m m).det at H
    rw [Matrix.det_mul, Matrix.det_one] at H
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rw [hz, mul_zero] at H
    exact zero_ne_one H

theorem shiftZero {d : ℕ} [NeZero d] : weighted (fun _ : Fin d => (0 : ℂ)) = 0 := by
  ext i j
  simp [weighted]

theorem shiftZeroDisplacement {m n : ℕ} [NeZero m] [NeZero n] (X : Mat m n) :
    weighted (fun _ : Fin m => (0 : ℂ)) * X -
      X * weighted (fun _ : Fin n => (0 : ℂ)) = 0 := by
  rw [shiftZero, shiftZero, Matrix.zero_mul, Matrix.mul_zero, sub_zero]

theorem shiftAccessAgree {m n : ℕ} (T : Access m n) (X Y : Mat m n)
    (h : ∀ p ∈ T.queries X, Y p.1 p.2 = X p.1 p.2) : T.output Y = T.output X := by
  induction T with
  | stop v => rfl
  | read i j branch ih =>
    simp only [Access.queries, List.mem_cons] at h
    simp only [Access.output, h (i, j) (Or.inl rfl)]
    exact ih _ (fun p hp => h p (Or.inr hp))

theorem shiftQueryBound {m n : ℕ} [NeZero m] [NeZero n] (T : Access m n)
    (H : ∀ X : Mat m n, T.output X = X *ᵥ (fun _ => 1)) :
    m * n ≤ (T.queries 0).length := by
  classical
  have hall (p : Fin m × Fin n) : p ∈ T.queries 0 := by
    by_contra hp
    let E : Mat m n := fun i j => if (i, j) = p then 1 else 0
    have hagree : T.output E = T.output 0 := by
      apply shiftAccessAgree
      intro q hq
      have hne : q ≠ p := fun he => hp (he ▸ hq)
      simpa only [E, Matrix.zero_apply, Prod.mk.eta] using (if_neg hne : (if q = p then (1 : ℂ) else 0) = 0)
    rw [H, H, Matrix.zero_mulVec] at hagree
    have hE : (E *ᵥ (fun _ => 1)) p.1 = 1 := by
      rcases p with ⟨i, j⟩
      simp [E, Matrix.mulVec, dotProduct, Finset.sum_ite_eq']
    exact one_ne_zero (hE.symm.trans (congrFun hagree p.1))
  have hs : (Finset.univ : Finset (Fin m × Fin n)) ⊆ (T.queries 0).toFinset := by
    intro p _
    simpa using hall p
  have hc := (Finset.card_le_card hs).trans (List.toFinset_card_le (T.queries 0))
  simpa using hc

theorem shiftColumnRight {m n : ℕ} [NeZero n] (X : Mat m n) (z : Fin n → ℂ) (j : Fin n) :
    col (X * weighted z) j = z j • col X (j + 1) := by
  funext i
  change (∑ k, X i k * (if k = j + 1 then z j else 0)) = z j * X i (j + 1)
  simp [mul_ite, Finset.sum_ite_eq', mul_comm]

theorem shiftColumnStep {m n : ℕ} [NeZero n] (A : Mat m m) (z : Fin n → ℂ) (X F : Mat m n)
    (H : A * X - X * weighted z = F) (j : Fin n) :
    z j • col X (j + 1) = A *ᵥ col X j - col F j := by
  have hj := congrArg (fun M => col M j) H
  change A *ᵥ col X j - col (X * weighted z) j = col F j at hj
  rw [shiftColumnRight] at hj
  rw [← hj, sub_sub_cancel]

theorem shiftAnchored {m n : ℕ} [NeZero n] (A : Mat m m) (z : Fin n → ℂ) (X F : Mat m n)
    (side : Fin n → Fin m → ℂ) (H : A * X - X * weighted z = F)
    (h0 : side 0 = col X 0) (hs : ∀ j, z j = 0 → side (j + 1) = col X (j + 1))
    (k : ℕ) : columnFrom A z F side k = col X (k : Fin n) := by
  induction k with
  | zero => simpa [columnFrom] using h0
  | succ k ih =>
    rw [columnFrom, ih, Nat.cast_succ]
    split
    · exact hs _ (by assumption)
    · rw [← shiftColumnStep A z X F H, inv_smul_smul₀ (by assumption)]

theorem shiftUnroll {m n : ℕ} [NeZero n] (A : Mat m m) (z : Fin n → ℂ) (X F : Mat m n)
    (H : A * X - X * weighted z = F) (k : ℕ) :
    arcWeight z 0 k • col X (k : Fin n) =
      A^k *ᵥ col X 0 -
        ∑ j ∈ Finset.range k, arcWeight z 0 j • (A^(k-1-j) *ᵥ col F (j : Fin n)) := by
  induction k with
  | zero => simp [arcWeight]
  | succ k ih =>
    have hprod : arcWeight z 0 (k + 1) = arcWeight z 0 k * z (k : Fin n) := by
      simp [arcWeight, Finset.prod_range_succ]
    rw [Nat.cast_succ, hprod, mul_smul, shiftColumnStep A z X F H,
      smul_sub, ← Matrix.mulVec_smul, ih, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_sum, Finset.sum_range_succ]
    have hsum : (∑ j ∈ Finset.range k,
        A *ᵥ (arcWeight z 0 j • (A^(k-1-j) *ᵥ col F (j : Fin n)))) =
        ∑ j ∈ Finset.range k, arcWeight z 0 j • (A^(k+1-1-j) *ᵥ col F (j : Fin n)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hpow : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hpow, pow_succ']
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    abel


theorem shiftTelescope {m n : ℕ} (A : Mat m m) (B : Mat n n) (X F : Mat m n)
    (H : A * X - X * B = F) (k : ℕ) :
    A ^ k * X - X * B ^ k = ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * F * B ^ j := by
  let G (j : ℕ) : Mat m n := A ^ (k - j) * X * B ^ j
  calc
    _ = ∑ j ∈ Finset.range k, (G j - G (j + 1)) := by
      rw [Finset.sum_range_sub']
      simp [G]
    _ = _ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only [G]
      have hj' := Finset.mem_range.mp hj
      have h₁ : k - j = (k - 1 - j) + 1 := by omega
      have h₂ : k - (j + 1) = k - 1 - j := by omega
      rw [h₁, h₂, pow_succ A, pow_succ' B, ← H,
        Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]

theorem shiftOuter {m n : ℕ} (u : Fin m → ℂ) (v x : Fin n → ℂ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  funext i
  simp only [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem shiftKrylov {m n : ℕ} [NeZero m] [NeZero n] (w : Fin m → ℂ) (z : Fin n → ℂ) :
    let A := weighted w
    let B := weighted z
    let β := ∏ j, z j
    let γ := (∏ i, w i) ^ (n / m.gcd n)
    let h := m / m.gcd n
    ∀ (r : ℕ) (g : Fin r → Fin m → ℂ) (f : Fin r → Fin n → ℂ)
      (X : Mat m n) (x : Fin n → ℂ),
      A * X - X * B = ∑ l, Matrix.vecMulVec (g l) (f l) → γ - β ^ h ≠ 0 →
      X *ᵥ x = resolventPoly (A ^ n) β γ h *ᵥ
        (∑ j ∈ Finset.range n, ∑ l,
          (f l ⬝ᵥ (B ^ j *ᵥ x)) • (A ^ (n - 1 - j) *ᵥ g l)) := by
  intro A B β γ h r g f X x H hne
  have hB : B ^ n = β • 1 := weightedCycle z
  have hC : (A ^ n) ^ h = γ • 1 := shiftPowerClosed n w
  have hinv := shiftResolve (A ^ n) β γ h hC hne
  have ht := shiftTelescope A B X (∑ l, Matrix.vecMulVec (g l) (f l)) H n
  have hleft : (A ^ n - β • 1) * X = A ^ n * X - X * B ^ n := by
    rw [hB, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [← hleft] at ht
  calc
    X *ᵥ x = resolventPoly (A ^ n) β γ h *ᵥ (((A ^ n - β • 1) * X) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    _ = _ := by
      rw [ht]
      congr 1
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.sum_mulVec, Matrix.mulVec_sum]
      simp only [shiftOuter, Matrix.mulVec_smul]

end OMA.S_mo_245140

open OMA.S_mo_245140 Matrix Fin.NatCast in
theorem OMA.solution : type_of% @OMA.S_mo_245140.main := by
  intro m n hm hn
  refine ⟨shiftZeroDisplacement, ?_, ?_⟩
  · intro T H
    exact shiftQueryBound T (fun X => H X (shiftZeroDisplacement X))
  · intro w z
    dsimp only
    refine ⟨shiftSpectrum n w (∏ j, z j), shiftKrylov w z, ?_, ?_⟩
    · exact shiftAnchored (weighted w) z
    · exact shiftUnroll (weighted w) z
