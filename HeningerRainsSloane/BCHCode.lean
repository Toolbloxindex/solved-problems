module

public import HeningerRainsSloane.OrbitTheorem
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Extended Primitive Narrow-Sense Binary BCH Codes and Theorem 1

Formalizes the complete BCH side of the proof of Conjecture 2 of Heninger, Rains, and
Sloane (*J. Combin. Theory Ser. A* 113(8), 2006, §4, p. 1739):
1. Binary digit expansion and Hamming weight bound `w_2(j) ≤ k - 1` for `0 ≤ j ≤ 2^k - 2`.
2. Parity-extended primitive narrow-sense binary BCH codes `EBCH F t` defined by exact
   moment equations `∑ z : F, (if c z = 1 then z ^ j else 0) = 0` for `0 ≤ j ≤ 2*t - 2`.
3. Exact weight-preserving equivalence with adding an overall parity check to the cyclic
   primitive narrow-sense binary BCH code with defining zeros `α, α^2, ..., α^{2t-2}`,
   plus cyclicity of `cyclicBCH` and existence of a primitive element `α : Fˣ`.
4. Vandermonde minimum distance bound `d ≥ 2 * t`.
5. Translation invariance of `EBCH F t` via binomial expansion of `(w + a)^j`.
6. Dual code `dualCode`, Frobenius linearity of `z ↦ z^(2^s)`, degree bound on binary
   check rows `z ↦ φ(z^j) ∈ reedMuller F (k - 1)`, dual inclusion
   `dualCode (EBCH F t) ≤ reedMuller F (k - 1)`, and primal inclusion
   `reedMuller F (m - k) ≤ EBCH F t`.
7. **Theorem 1 (Heninger-Rains-Sloane Conjecture 2)** for ALL `m ≥ 1` and
   `1 ≤ t ≤ 2^(m-1)` over any finite field `F` of cardinality `2^m`.
-/

@[expose] public section

namespace HeningerRainsSloane

open PowerSeries
open scoped BigOperators

/-! ## Section 1: Binary Expansion and Binary Hamming Weight Bound -/

/-- The support of the base-2 expansion of `j` inside `Fin k`. -/
def bitSupport (k j : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun s : Fin k => Nat.testBit j s

/-- Binary reconstruction: every `j < 2^k` equals the sum of `2^s` over its set bits `s < k`. -/
theorem sum_pow_two_bitSupport {k j : ℕ} (hj : j < 2 ^ k) :
    ∑ s ∈ bitSupport k j, 2 ^ (s : ℕ) = j := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by simp at hj; exact hj
    subst hj0
    simp [bitSupport]
  | succ k ih =>
    have hdiv : j / 2 < 2 ^ k := by
      rw [pow_succ'] at hj
      omega
    have hsum : ∑ s ∈ bitSupport (k + 1) j, 2 ^ (s : ℕ) =
        ∑ s : Fin (k + 1), if Nat.testBit j s then 2 ^ (s : ℕ) else 0 := by
      simp [bitSupport, Finset.sum_filter]
    rw [hsum, Fin.sum_univ_succ]
    have hzero : (if Nat.testBit j ((0 : Fin (k + 1)) : ℕ) then
        2 ^ ((0 : Fin (k + 1)) : ℕ) else 0) = j % 2 := by
      simp only [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
      · simp [h0]
      · simp [h1]
    have htail : ∑ s : Fin k, (if Nat.testBit j s.succ then 2 ^ (s.succ : ℕ) else 0) =
        2 * ∑ s ∈ bitSupport k (j / 2), 2 ^ (s : ℕ) := by
      rw [Finset.mul_sum]
      have hfilt : ∑ s ∈ bitSupport k (j / 2), 2 * 2 ^ (s : ℕ) =
          ∑ s : Fin k, if Nat.testBit (j / 2) s then 2 * 2 ^ (s : ℕ) else 0 := by
        simp [bitSupport, Finset.sum_filter]
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fin.val_succ, Nat.testBit_succ, pow_succ']
    rw [hzero, htail, ih hdiv]
    omega

private theorem sum_pow_two_fin (k : ℕ) :
    ∑ s : Fin k, 2 ^ (s : ℕ) = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Binary Hamming weight bound: every `0 ≤ j ≤ 2^k - 2` (`k ≥ 1`) has at most `k - 1`
ones in its binary expansion. -/
theorem card_bitSupport_le {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ 2 ^ k - 2) :
    (bitSupport k j).card ≤ k - 1 := by
  have hlt : j < 2 ^ k := by
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hle_k : (bitSupport k j).card ≤ k := by
    simpa using Finset.card_le_univ (bitSupport k j)
  by_contra hgt
  have heq_card : (bitSupport k j).card = k := by omega
  have huniv : bitSupport k j = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using heq_card)
  have hj_eq : j = 2 ^ k - 1 := by
    rw [← sum_pow_two_bitSupport hlt, huniv, sum_pow_two_fin]
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-- Least power-of-two exponent `k = Nat.clog 2 (2 * t)` satisfies all properties of
Conjecture 2's parameter `d' = 2^k`. -/
theorem clog_two_mul_spec {m t : ℕ} (ht : 1 ≤ t) (htm : 2 * t ≤ 2 ^ m) :
    let k := Nat.clog 2 (2 * t)
    1 ≤ k ∧ k ≤ m ∧ 2 ^ (k - 1) < 2 * t ∧ 2 * t ≤ 2 ^ k ∧ 2 ^ m / 2 ^ k = 2 ^ (m - k) := by
  intro k
  have hk_pos : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
  have hk_le : k ≤ m := (Nat.clog_le_iff_le_pow (by decide)).mpr htm
  have hle_pow : 2 * t ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by decide)).mp (le_refl k)
  have hlt_prev : 2 ^ (k - 1) < 2 * t := by
    by_contra hge
    push Not at hge
    have : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
    omega
  have hdiv : 2 ^ m / 2 ^ k = 2 ^ (m - k) := by
    rw [← Nat.pow_div hk_le (by decide)]
  exact ⟨hk_pos, hk_le, hlt_prev, hle_pow, hdiv⟩

/-! ## Section 2: Characteristic-2 Finite Field Helpers -/

/-- Any finite field of cardinality `2^m` has characteristic `2`. -/
theorem charP_two_of_card_two_pow {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) :
    CharP F 2 := by
  obtain ⟨n, hprime, hcard_p⟩ := FiniteField.card F (ringChar F)
  have hdvd : ringChar F ∣ 2 ^ m := by
    rw [← hcard, hcard_p]
    exact dvd_pow_self _ (Nat.ne_of_gt n.pos)
  have hdvd2 : ringChar F ∣ 2 := hprime.dvd_of_dvd_pow hdvd
  have hrc : ringChar F = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd2
  rw [← hrc]
  exact ringChar.charP F

/-- Any field with an `Algebra (ZMod 2) F` structure has characteristic `2`. -/
theorem charP_two_of_algebra_zmod_two {F : Type*} [Field F] [Algebra (ZMod 2) F] :
    CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- A finite field of cardinality `2^m` has `ZMod 2`-dimension `m`. -/
theorem finrank_zmod_two_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) :
    Module.finrank (ZMod 2) F = m := by
  have h : 2 ^ Module.finrank (ZMod 2) F = 2 ^ m := by
    rw [← hcard, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  exact Nat.pow_right_injective (by decide : 1 < 2) h

theorem charP_two_add_pow_two_pow {F : Type*} [CommRing F] [CharP F 2]
    (s : ℕ) (x y : F) :
    (x + y) ^ (2 ^ s) = x ^ (2 ^ s) + y ^ (2 ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc (x ^ 2 ^ s + y ^ 2 ^ s) ^ 2
        = (x ^ 2 ^ s) ^ 2 + 2 * (x ^ 2 ^ s * y ^ 2 ^ s) + (y ^ 2 ^ s) ^ 2 := by ring
      _ = (x ^ 2 ^ s) ^ 2 + (y ^ 2 ^ s) ^ 2 := by rw [h2, zero_mul, add_zero]

/-- The iterated Frobenius map `z ↦ z^(2^s)` as a `ZMod 2`-linear endomorphism of a
characteristic-2 `ZMod 2`-algebra. -/
def frobeniusPowLinear (F : Type*) [CommRing F] [Algebra (ZMod 2) F] [CharP F 2] (s : ℕ) :
    F →ₗ[ZMod 2] F where
  toFun z := z ^ (2 ^ s)
  map_add' x y := charP_two_add_pow_two_pow s x y
  map_smul' a z := by
    fin_cases a
    · change ((0 : ZMod 2) • z) ^ (2 ^ s) = (0 : ZMod 2) • z ^ (2 ^ s)
      rw [zero_smul, zero_smul, zero_pow (Nat.ne_of_gt (Nat.two_pow_pos s))]
    · change ((1 : ZMod 2) • z) ^ (2 ^ s) = (1 : ZMod 2) • z ^ (2 ^ s)
      simp

/-! ## Section 3: Parity-Extended BCH Moments, Translation Invariance, and Cyclic Equivalence -/

/-- Exact BCH moment of order `j` for a binary word `c : F → ZMod 2` (with `0^0 = 1`).
Order `j = 0` imposes the overall parity check. -/
def ebchMoment {F : Type*} [CommRing F] [Fintype F] (c : F → ZMod 2) (j : ℕ) : F :=
  ∑ z : F, if c z = 1 then z ^ j else 0

theorem zmod2_ite_eq_cast {F : Type*} [CommRing F] [CharP F 2] (a : ZMod 2) (u : F) :
    (if a = 1 then u else 0) = ZMod.castHom (dvd_refl 2) F a * u := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · left; rfl
    · right; rfl
  rcases ha with rfl | rfl <;> simp

private theorem zmod2_ite_eq_smul {F : Type*} [CommRing F] [Algebra (ZMod 2) F] (a : ZMod 2)
    (u : F) :
    (if a = 1 then u else 0) = a • u := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · left; rfl
    · right; rfl
  rcases ha with rfl | rfl <;> simp

theorem ebchMoment_eq_sum_cast {F : Type*} [CommRing F] [Fintype F] [CharP F 2]
    (c : F → ZMod 2) (j : ℕ) :
    ebchMoment c j = ∑ z : F, ZMod.castHom (dvd_refl 2) F (c z) * z ^ j := by
  unfold ebchMoment
  apply Finset.sum_congr rfl
  intro z _
  exact zmod2_ite_eq_cast (c z) (z ^ j)

theorem ebchMoment_eq_sum_smul {F : Type*} [CommRing F] [Fintype F] [Algebra (ZMod 2) F]
    (c : F → ZMod 2) (j : ℕ) :
    ebchMoment c j = ∑ z : F, c z • z ^ j := by
  unfold ebchMoment
  apply Finset.sum_congr rfl
  intro z _
  exact zmod2_ite_eq_smul (c z) (z ^ j)

/-- Set of codewords of the parity-extended primitive narrow-sense binary BCH code
of length `|F|` and designed distance `2 * t` (requiring moments `0 ≤ j ≤ 2*t - 2` to vanish). -/
def EBCHSet (F : Type*) [CommRing F] [Fintype F] (t : ℕ) : Set (F → ZMod 2) :=
  {c | ∀ j ≤ 2 * t - 2, ebchMoment c j = 0}

/-- The parity-extended primitive narrow-sense binary BCH code as a `ZMod 2`-subspace
of `F → ZMod 2`. -/
def EBCH (F : Type*) [Field F] [Fintype F] [CharP F 2] (t : ℕ) :
    Submodule (ZMod 2) (F → ZMod 2) where
  carrier := EBCHSet F t
  zero_mem' := by
    intro j _
    simp [ebchMoment]
  add_mem' {c₁ c₂} h₁ h₂ := by
    intro j hj
    rw [ebchMoment_eq_sum_cast]
    have hadd : ∑ z : F, ZMod.castHom (dvd_refl 2) F ((c₁ + c₂) z) * z ^ j =
        (∑ z : F, ZMod.castHom (dvd_refl 2) F (c₁ z) * z ^ j) +
        (∑ z : F, ZMod.castHom (dvd_refl 2) F (c₂ z) * z ^ j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp [map_add, add_mul]
    rw [hadd, ← ebchMoment_eq_sum_cast, ← ebchMoment_eq_sum_cast, h₁ j hj, h₂ j hj, add_zero]
  smul_mem' a c hc := by
    intro j hj
    rw [ebchMoment_eq_sum_cast]
    have hsmul : ∑ z : F, ZMod.castHom (dvd_refl 2) F ((a • c) z) * z ^ j =
        ZMod.castHom (dvd_refl 2) F a * ∑ z : F, ZMod.castHom (dvd_refl 2) F (c z) * z ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp [map_mul, mul_assoc]
    rw [hsmul, ← ebchMoment_eq_sum_cast, hc j hj, mul_zero]

theorem mem_EBCH_iff {F : Type*} [Field F] [Fintype F] [CharP F 2] (t : ℕ) (c : F → ZMod 2) :
    c ∈ EBCH F t ↔ c ∈ EBCHSet F t := Iff.rfl

/-- Translation invariance of initial BCH moments via binomial expansion of `(w + (-a))^j`. -/
theorem ebchMoment_translate {F : Type*} [CommRing F] [Fintype F] [CharP F 2]
    (c : F → ZMod 2) (a : F) (J : ℕ) (hc : ∀ i ≤ J, ebchMoment c i = 0) :
    ∀ j ≤ J, ebchMoment (fun z => c (z + a)) j = 0 := by
  intro j hj
  rw [ebchMoment_eq_sum_cast]
  calc
    ∑ z : F, ZMod.castHom (dvd_refl 2) F (c (z + a)) * z ^ j
        = ∑ w : F, ZMod.castHom (dvd_refl 2) F (c w) * (w + (-a)) ^ j := by
          apply Fintype.sum_equiv (Equiv.addRight a)
          intro z
          simp
    _ = ∑ i ∈ Finset.range (j + 1),
          (∑ w : F, ZMod.castHom (dvd_refl 2) F (c w) * w ^ i) *
            ((-a) ^ (j - i) * ↑(j.choose i)) := by
          simp only [add_pow, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul, mul_assoc]
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [← ebchMoment_eq_sum_cast, hc i (hi'.trans hj), zero_mul]

/-- Translation invariance of `EBCH F t`. -/
theorem EBCH_translate {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (t : ℕ) (a : F) {c : F → ZMod 2} (hc : c ∈ EBCH F t) :
    (fun z => c (z + a)) ∈ EBCH F t :=
  ebchMoment_translate c a (2 * t - 2) hc

/-- Word polynomial `∑ i, u_i X^i ∈ F[X]` of a length-`n` binary word `u`. -/
noncomputable def wordPoly {F : Type*} [CommRing F] {n : ℕ} (u : Fin n → ZMod 2) :
    Polynomial F :=
  ∑ i : Fin n, if u i = 1 then Polynomial.X ^ (i : ℕ) else 0

theorem eval_wordPoly {F : Type*} [CommRing F] {n : ℕ} (u : Fin n → ZMod 2) (x : F) :
    Polynomial.eval x (wordPoly u) = ∑ i : Fin n, if u i = 1 then x ^ (i : ℕ) else 0 := by
  unfold wordPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- Underlying codeword set of the cyclic primitive narrow-sense binary BCH code of length `n`
and designed distance `2 * t - 1`, defined by the consecutive defining zeros
`α, α^2, ..., α^{2t-2}`. -/
def cyclicBCHSet {F : Type*} [Field F] [CharP F 2] (α : Fˣ) (n t : ℕ) :
    Set (Fin n → ZMod 2) :=
  {u | ∀ j, 1 ≤ j → j ≤ 2 * t - 2 →
    Polynomial.eval ((α : F) ^ j) (wordPoly (F := F) u) = 0}

/-- The cyclic primitive narrow-sense binary BCH code of length `n` and designed distance
`2 * t - 1`, defined by the consecutive defining zeros `α, α^2, ..., α^{2t-2}`. -/
def cyclicBCH {F : Type*} [Field F] [CharP F 2] (α : Fˣ) (n t : ℕ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := cyclicBCHSet α n t
  zero_mem' := by
    intro j _ _
    simp [eval_wordPoly]
  add_mem' {u₁ u₂} h₁ h₂ := by
    intro j hj1 hj2
    have hrewrite : ∀ u : Fin n → ZMod 2,
        Polynomial.eval ((α : F) ^ j) (wordPoly (F := F) u) =
          ∑ i : Fin n, ZMod.castHom (dvd_refl 2) F (u i) * ((α : F) ^ j) ^ (i : ℕ) := by
      intro u
      rw [eval_wordPoly]
      apply Finset.sum_congr rfl
      intro i _
      exact zmod2_ite_eq_cast (u i) _
    rw [hrewrite]
    have hsplit : ∑ i : Fin n, ZMod.castHom (dvd_refl 2) F ((u₁ + u₂) i) * ((α : F) ^ j) ^ (i : ℕ) =
        (∑ i : Fin n, ZMod.castHom (dvd_refl 2) F (u₁ i) * ((α : F) ^ j) ^ (i : ℕ)) +
        (∑ i : Fin n, ZMod.castHom (dvd_refl 2) F (u₂ i) * ((α : F) ^ j) ^ (i : ℕ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [map_add, add_mul]
    rw [hsplit, ← hrewrite u₁, ← hrewrite u₂, h₁ j hj1 hj2, h₂ j hj1 hj2, add_zero]
  smul_mem' a u hu := by
    intro j hj1 hj2
    have hrewrite : ∀ v : Fin n → ZMod 2,
        Polynomial.eval ((α : F) ^ j) (wordPoly (F := F) v) =
          ∑ i : Fin n, ZMod.castHom (dvd_refl 2) F (v i) * ((α : F) ^ j) ^ (i : ℕ) := by
      intro v
      rw [eval_wordPoly]
      apply Finset.sum_congr rfl
      intro i _
      exact zmod2_ite_eq_cast (v i) _
    rw [hrewrite]
    have hmul : ∑ i : Fin n, ZMod.castHom (dvd_refl 2) F ((a • u) i) * ((α : F) ^ j) ^ (i : ℕ) =
        ZMod.castHom (dvd_refl 2) F a *
          ∑ i : Fin n, ZMod.castHom (dvd_refl 2) F (u i) * ((α : F) ^ j) ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [map_mul, mul_assoc]
    rw [hmul, ← hrewrite u, hu j hj1 hj2, mul_zero]

/-- `cyclicBCH α n t` is invariant under cyclic shifts whenever `α^n = 1`. -/
theorem cyclicBCH_isCyclic {F : Type*} [Field F] [CharP F 2]
    {α : Fˣ} {n t : ℕ} (hn : 1 ≤ n) (hαn : (α : F) ^ n = 1)
    {u : Fin n → ZMod 2} (hu : u ∈ cyclicBCH α n t) :
    (fun i : Fin n => u ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ (by omega)⟩) ∈ cyclicBCH α n t := by
  intro j hj1 hj2
  have hαj_ne : (α : F) ^ j ≠ 0 := pow_ne_zero j α.ne_zero
  apply (mul_right_inj' hαj_ne).mp
  rw [mul_zero, eval_wordPoly, Finset.mul_sum]
  have hshift :
      ∑ i : Fin n, (α : F) ^ j *
        (if u ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ (by omega)⟩ = 1 then
          ((α : F) ^ j) ^ (i : ℕ) else 0) =
      ∑ k : Fin n, if u k = 1 then ((α : F) ^ j) ^ (k : ℕ) else 0 := by
    let σ : Fin n ≃ Fin n :=
      { toFun := fun i => ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun k => ⟨((k : ℕ) + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext
          dsimp only
          have hi : (i : ℕ) < n := i.isLt
          have h1 : (((i : ℕ) + 1) % n + (n - 1)) % n = ((i : ℕ) + 1 + (n - 1)) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have h2 : (i : ℕ) + 1 + (n - 1) = (i : ℕ) + n := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        right_inv := fun k => by
          ext
          dsimp only
          have hk : (k : ℕ) < n := k.isLt
          have h1 : (((k : ℕ) + (n - 1)) % n + 1) % n = ((k : ℕ) + (n - 1) + 1) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have h2 : (k : ℕ) + (n - 1) + 1 = (k : ℕ) + n := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk] }
    apply Fintype.sum_equiv σ
    intro i
    change (α : F) ^ j * (if u (σ i) = 1 then ((α : F) ^ j) ^ (i : ℕ) else 0) =
      if u (σ i) = 1 then ((α : F) ^ j) ^ (σ i : ℕ) else 0
    by_cases h : u (σ i) = 1
    · rw [ite_eq_left h, ite_eq_left h, ← pow_succ']
      by_cases hlast : (i : ℕ) + 1 < n
      · have hσ : (σ i : ℕ) = (i : ℕ) + 1 := Nat.mod_eq_of_lt hlast
        rw [hσ]
      · have hlast' : (i : ℕ) + 1 = n := by omega
        have hσ : (σ i : ℕ) = 0 := by
          change ((i : ℕ) + 1) % n = 0
          rw [hlast', Nat.mod_self]
        rw [hσ, hlast', pow_zero, ← pow_mul, mul_comm, pow_mul, hαn, one_pow]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hshift, ← eval_wordPoly]
  exact hu j hj1 hj2

/-- Underlying codeword set of the overall parity-check extension of `cyclicBCHSet α n t`
on `Option (Fin n)`, where `none` indexes the overall parity bit and `some i` indexes
coordinate `i` of the cyclic code. -/
def extendedCyclicBCHSet {F : Type*} [Field F] [CharP F 2] (α : Fˣ) (n t : ℕ) :
    Set (Option (Fin n) → ZMod 2) :=
  {c | (fun i => c (some i)) ∈ cyclicBCHSet α n t ∧
    c none + ∑ i : Fin n, c (some i) = 0}

/-- Overall parity-check extension of `cyclicBCH α n t` on `Option (Fin n)`, where `none`
indexes the overall parity bit and `some i` indexes coordinate `i` of the cyclic code. -/
def extendedCyclicBCH {F : Type*} [Field F] [CharP F 2] (α : Fˣ) (n t : ℕ) :
    Submodule (ZMod 2) (Option (Fin n) → ZMod 2) where
  carrier := extendedCyclicBCHSet α n t
  zero_mem' := by
    refine ⟨(cyclicBCH α n t).zero_mem, by simp⟩
  add_mem' {c₁ c₂} h₁ h₂ := by
    refine ⟨(cyclicBCH α n t).add_mem h₁.1 h₂.1, ?_⟩
    change (c₁ none + c₂ none) + ∑ i : Fin n, (c₁ (some i) + c₂ (some i)) = 0
    rw [Finset.sum_add_distrib]
    calc (c₁ none + c₂ none) + (∑ i, c₁ (some i) + ∑ i, c₂ (some i))
        = (c₁ none + ∑ i, c₁ (some i)) + (c₂ none + ∑ i, c₂ (some i)) := by ring
      _ = 0 := by rw [h₁.2, h₂.2, add_zero]
  smul_mem' a c hc := by
    refine ⟨(cyclicBCH α n t).smul_mem a hc.1, ?_⟩
    change a * c none + ∑ i : Fin n, a * c (some i) = 0
    rw [← Finset.mul_sum, ← mul_add, hc.2, mul_zero]

/-- Every finite field `F` of cardinality `2^m` (`m ≥ 1`) possesses a primitive element
`α : Fˣ` of multiplicative order `2^m - 1`. -/
theorem exists_primitive_element {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) :
    ∃ α : Fˣ, orderOf α = 2 ^ m - 1 := by
  classical
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨α, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card,
    Fintype.card_units, hcard]

/-- Coordinate bijection `Option (Fin (2^m - 1)) ≃ F` sending `none ↦ 0` and
`some i ↦ α^i` for a primitive element `α : Fˣ`. -/
noncomputable def coordEquiv {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1) :
    Option (Fin (2 ^ m - 1)) ≃ F := by
  classical
  have hinj_units : Function.Injective (fun i : Fin (2 ^ m - 1) => α ^ (i : ℕ)) := by
    intro i j hij
    have hle_eq : ∀ a b : Fin (2 ^ m - 1), (a : ℕ) ≤ (b : ℕ) → α ^ (a : ℕ) = α ^ (b : ℕ) → a = b := by
      intro a b hab heq
      have hpow1 : α ^ ((b : ℕ) - (a : ℕ)) = 1 := by
        apply mul_left_cancel (a := α ^ (a : ℕ))
        rw [← pow_add, Nat.add_sub_of_le hab, mul_one, heq]
      have hdvd : orderOf α ∣ (b : ℕ) - (a : ℕ) := orderOf_dvd_iff_pow_eq_one.mpr hpow1
      have hlt : (b : ℕ) - (a : ℕ) < orderOf α := by
        have hb : (b : ℕ) < 2 ^ m - 1 := b.isLt
        omega
      have hzero : (b : ℕ) - (a : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    rcases le_total (i : ℕ) (j : ℕ) with h | h
    · exact hle_eq i j h hij
    · exact (hle_eq j i h hij.symm).symm
  have hcard_units : Fintype.card Fˣ = 2 ^ m - 1 := by
    rw [Fintype.card_units, hcard]
  have hbij_units : Function.Bijective (fun i : Fin (2 ^ m - 1) => α ^ (i : ℕ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_units, by simp [hcard_units]⟩
  let eUnits : Fin (2 ^ m - 1) ≃ Fˣ := Equiv.ofBijective _ hbij_units
  let eOpt : Option Fˣ ≃ F :=
    { toFun := fun o => Option.elim o 0 Units.val
      invFun := fun z => if hz : z = 0 then none else some (Units.mk0 z hz)
      left_inv := fun o => by
        cases o with
        | none => simp
        | some u => simp [u.ne_zero]
      right_inv := fun z => by
        by_cases hz : z = 0 <;> simp [hz] }
  exact (Equiv.optionCongr eUnits).trans eOpt

theorem coordEquiv_none {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1) :
    coordEquiv hcard α hα none = 0 := rfl

theorem coordEquiv_some {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1)
    (i : Fin (2 ^ m - 1)) :
    coordEquiv hcard α hα (some i) = (α : F) ^ (i : ℕ) := by
  simp [coordEquiv]

/-- Exact coordinate equivalence between `EBCH F t` (moment model) and
`extendedCyclicBCH α (2^m - 1) t` (overall parity check added to the cyclic BCH code
with defining zeros `α, α^2, ..., α^{2t-2}`). -/
theorem mem_EBCH_iff_mem_extendedCyclicBCH {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1)
    (t : ℕ) (c : F → ZMod 2) :
    c ∈ EBCH F t ↔
      (fun o => c (coordEquiv hcard α hα o)) ∈ extendedCyclicBCH α (2 ^ m - 1) t := by
  let e := coordEquiv hcard α hα
  have hmom0 : ebchMoment c 0 = 0 ↔
      c (e none) + ∑ i : Fin (2 ^ m - 1), c (e (some i)) = 0 := by
    rw [ebchMoment_eq_sum_cast]
    have hsum : ∑ z : F, ZMod.castHom (dvd_refl 2) F (c z) * z ^ 0 =
        ZMod.castHom (dvd_refl 2) F (c (e none) + ∑ i : Fin (2 ^ m - 1), c (e (some i))) := by
      rw [← Fintype.sum_equiv e (fun o => ZMod.castHom (dvd_refl 2) F (c (e o)) * (e o) ^ 0)
        (fun z => ZMod.castHom (dvd_refl 2) F (c z) * z ^ 0) (fun _ => rfl)]
      rw [Fintype.sum_option]
      simp only [pow_zero, mul_one, map_add, map_sum]
    rw [hsum]
    have hinj : Function.Injective (ZMod.castHom (dvd_refl 2) F) :=
      RingHom.injective (ZMod.castHom (dvd_refl 2) F)
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  have hmom_pos : ∀ j, 1 ≤ j →
      ebchMoment c j =
        Polynomial.eval ((α : F) ^ j) (wordPoly (F := F) (fun i => c (e (some i)))) := by
    intro j hj
    rw [eval_wordPoly]
    unfold ebchMoment
    rw [← Fintype.sum_equiv e (fun o => if c (e o) = 1 then (e o) ^ j else 0)
      (fun z => if c z = 1 then z ^ j else 0) (fun _ => rfl)]
    rw [Fintype.sum_option]
    have he0 : (e none) ^ j = 0 := by
      rw [coordEquiv_none, zero_pow (by omega)]
    rw [he0, ite_self, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [coordEquiv_some, ← pow_mul, mul_comm (i : ℕ) j, pow_mul]
  constructor
  · intro hc
    refine ⟨?_, hmom0.mp (hc 0 (Nat.zero_le _))⟩
    intro j hj1 hj2
    rw [← hmom_pos j hj1]
    exact hc j hj2
  · rintro ⟨hcyc, hpar⟩ j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hmom0.mpr hpar
    · rw [hmom_pos j hjpos]
      exact hcyc j hjpos hj

/-- The weight enumerator of the parity-extended cyclic primitive narrow-sense binary BCH
code equals the weight enumerator of `EBCH F t`. -/
theorem weightSeries_extendedCyclicBCH_eq_EBCH {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1) (t : ℕ) :
    weightSeries (extendedCyclicBCH α (2 ^ m - 1) t : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) =
      weightSeries (EBCH F t : Set (F → ZMod 2)) := by
  apply weightSeries_congr_equiv (coordEquiv hcard α hα)
  intro c
  exact (mem_EBCH_iff_mem_extendedCyclicBCH hcard α hα t c).symm

/-! ## Section 4: Vandermonde Minimum Distance Bound (`d ≥ 2 * t`) -/

/-- Vandermonde minimum distance bound: every nonzero codeword of `EBCH F t` has
Hamming weight at least `2 * t`. -/
theorem EBCH_min_distance {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (t : ℕ) {c : F → ZMod 2} (hc : c ∈ EBCH F t) (hne : c ≠ 0) :
    2 * t ≤ hammingWeight c := by
  classical
  by_contra hlt
  push Not at hlt
  let S : Finset F := Finset.univ.filter fun z => c z ≠ 0
  have hw_eq : S.card = hammingWeight c := rfl
  set w := S.card
  have hw_pos : 0 < w := by
    by_contra h0
    have hw0 : hammingWeight c = 0 := by omega
    exact hne ((hammingWeight_eq_zero_iff c).mp hw0)
  let e : Fin w ≃ S := S.equivFin.symm
  let v : Fin w → F := fun i => (e i).val
  have hv_inj : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
  let M : Matrix (Fin w) (Fin w) F := Matrix.vandermonde v
  have hdet : M.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff (v := v)).mpr hv_inj
  have hvec : Matrix.vecMul (fun _ : Fin w => (1 : F)) M = 0 := by
    funext j
    change ∑ i : Fin w, (1 : F) * M i j = 0
    have hj_le : (j : ℕ) ≤ 2 * t - 2 := by omega
    have hmom := hc (j : ℕ) hj_le
    unfold ebchMoment at hmom
    have hsum_S : ∑ z : F, (if c z = 1 then z ^ (j : ℕ) else 0) =
        ∑ z ∈ S, z ^ (j : ℕ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · intro h1; rw [h1]; decide
        · intro hne0
          have hcz : c z = 0 ∨ c z = 1 := by
            generalize c z = v
            fin_cases v
            · left; rfl
            · right; rfl
          rcases hcz with h0 | h1
          · exact absurd h0 hne0
          · exact h1
      · intro z _
        rfl
    rw [hsum_S] at hmom
    have hsum_v : ∑ i : Fin w, (1 : F) * M i j = ∑ z ∈ S, z ^ (j : ℕ) := by
      simp only [one_mul, M, Matrix.vandermonde_apply, v]
      rw [← Finset.sum_coe_sort S (fun z => z ^ (j : ℕ))]
      exact Equiv.sum_comp e (fun s : S => s.val ^ (j : ℕ))
    rw [hsum_v, hmom]
  have h10 : (fun _ : Fin w => (1 : F)) = 0 := by
    calc (fun _ : Fin w => (1 : F))
        = Matrix.vecMul (fun _ : Fin w => (1 : F)) (1 : Matrix (Fin w) (Fin w) F) := by
          simp
      _ = Matrix.vecMul (fun _ : Fin w => (1 : F)) (M * M⁻¹) := by
          rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)]
      _ = Matrix.vecMul (Matrix.vecMul (fun _ : Fin w => (1 : F)) M) M⁻¹ := by
          rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  have hcontra : (1 : F) = 0 := congrFun h10 ⟨0, hw_pos⟩
  exact one_ne_zero hcontra

/-- Vandermonde minimum distance bound for `extendedCyclicBCH α (2^m - 1) t`. -/
theorem extendedCyclicBCH_min_distance {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1)
    (t : ℕ) {c : Option (Fin (2 ^ m - 1)) → ZMod 2}
    (hc : c ∈ extendedCyclicBCH α (2 ^ m - 1) t) (hne : c ≠ 0) :
    2 * t ≤ hammingWeight c := by
  let e := coordEquiv hcard α hα
  let c' : F → ZMod 2 := fun z => c (e.symm z)
  have hc' : c' ∈ EBCH F t := by
    rw [mem_EBCH_iff_mem_extendedCyclicBCH hcard α hα]
    simpa [c', e] using hc
  have hne' : c' ≠ 0 := by
    intro h0
    apply hne
    funext o
    have := congrFun h0 (e o)
    simpa [c'] using this
  have hw : hammingWeight c' = hammingWeight c :=
    hammingWeight_comp_equiv e.symm c
  rw [← hw]
  exact EBCH_min_distance t hc' hne'

/-! ## Section 5: Dual Codes, Frobenius Degree Bound, and `C^⊥ ⊆ RM(k - 1, m)` -/

/-- Binary inner product on `V → ZMod 2`. -/
def dotProd {V : Type*} [Fintype V] (f g : V → ZMod 2) : ZMod 2 :=
  ∑ x : V, f x * g x

theorem dotProd_comm {V : Type*} [Fintype V] (f g : V → ZMod 2) :
    dotProd f g = dotProd g f := by
  unfold dotProd
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm (f x) (g x)

/-- Orthogonal dual code `C^⊥` of a binary linear code `C ≤ (V → ZMod 2)`. -/
def dualCode {V : Type*} [Fintype V] (C : Submodule (ZMod 2) (V → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {h | ∀ c ∈ C, dotProd h c = 0}
  zero_mem' := by intro c _; simp [dotProd]
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    intro c hc
    simp only [dotProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    change dotProd h₁ c + dotProd h₂ c = 0
    rw [hh₁ c hc, hh₂ c hc, add_zero]
  smul_mem' a h hh := by
    intro c hc
    simp only [dotProd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    change a * dotProd h c = 0
    rw [hh c hc, mul_zero]

theorem dualCode_antitone {V : Type*} [Fintype V]
    {C₁ C₂ : Submodule (ZMod 2) (V → ZMod 2)} (h : C₁ ≤ C₂) :
    dualCode C₂ ≤ dualCode C₁ :=
  fun _ hh c hc => hh c (h hc)

theorem le_dualCode_dualCode {V : Type*} [Fintype V]
    (C : Submodule (ZMod 2) (V → ZMod 2)) :
    C ≤ dualCode (dualCode C) := by
  intro c hc h hh
  rw [dotProd_comm]
  exact hh c hc

/-- Dimension identity `finrank C + finrank (dualCode C) = finrank (V → ZMod 2)`. -/
theorem finrank_add_finrank_dualCode {V : Type*} [Fintype V]
    (C : Submodule (ZMod 2) (V → ZMod 2)) :
    Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (dualCode C) =
      Module.finrank (ZMod 2) (V → ZMod 2) := by
  classical
  let res : (V → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) C :=
    { toFun := fun f =>
        { toFun := fun c => dotProd f c.val
          map_add' := fun c₁ c₂ => by
            simp only [dotProd, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a c => by
            simp only [dotProd, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_left_comm, ← Finset.mul_sum] }
      map_add' := fun f₁ f₂ => by
        ext c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, dotProd, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        ext c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          dotProd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker res = dualCode C := by
    ext f
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro hf c hc
      exact hf ⟨c, hc⟩
    · intro hf c
      exact hf c.val c.property
  have hsurj : Function.Surjective res := by
    intro L
    obtain ⟨π, hπ⟩ := C.subtype.exists_leftInverse_of_injective C.ker_subtype
    let L' : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 := L.comp π
    refine ⟨fun x => L' (Pi.single x 1), ?_⟩
    ext c
    change ∑ x : V, L' (Pi.single x 1) * c.val x = L c
    have hc_decomp : c.val = ∑ x : V, c.val x • Pi.single x (1 : ZMod 2) := by
      funext y
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    have hL' : L' c.val = L c := by
      have hπc : π c.val = c := LinearMap.congr_fun hπ c
      change L (π c.val) = L c
      rw [hπc]
    rw [← hL']
    conv_rhs => rw [hc_decomp, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hrange : LinearMap.range res = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq] at hrn
  exact hrn

/-- Double-dual involution `dualCode (dualCode C) = C` for binary linear codes. -/
theorem dualCode_dualCode {V : Type*} [Fintype V]
    (C : Submodule (ZMod 2) (V → ZMod 2)) :
    dualCode (dualCode C) = C := by
  have hle : C ≤ dualCode (dualCode C) := le_dualCode_dualCode C
  have h1 := finrank_add_finrank_dualCode C
  have h2 := finrank_add_finrank_dualCode (dualCode C)
  have hdim : Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) (dualCode (dualCode C)) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- Key degree bound: for any finite-dimensional `ZMod 2`-algebra `F`, any `d` `ZMod 2`-linear
endomorphisms `T : Fin d → (F →ₗ[ZMod 2] F)`, and any `ZMod 2`-linear functional
`φ : F →ₗ[ZMod 2] ZMod 2`, the coordinate function `z ↦ φ (∏ i, T i z)` lies in
`reedMuller F d`. -/
theorem linearForm_prod_mem_reedMuller {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (d : ℕ) (T : Fin d → (F →ₗ[ZMod 2] F)) (φ : F →ₗ[ZMod 2] ZMod 2) :
    (fun z : F => φ (∏ i : Fin d, T i z)) ∈ reedMuller F d := by
  induction d generalizing φ with
  | zero =>
    simpa using const_mem_reedMuller (V := F) 0 (φ 1)
  | succ d ih =>
    let b := Module.finBasis (ZMod 2) F
    have hexpand : (fun z : F => φ (∏ i : Fin (d + 1), T i z)) =
        ∑ α, (fun z : F => b.repr (T 0 z) α) *
          (fun z : F => (φ.comp (LinearMap.mulLeft (ZMod 2) (b α)))
            (∏ i : Fin d, T i.succ z)) := by
      funext z
      rw [Finset.sum_apply, Fin.prod_univ_succ]
      conv_lhs => rw [← b.sum_repr (T 0 z)]
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro α _
      simp [LinearMap.mulLeft_apply, map_smul, smul_eq_mul]
    rw [hexpand]
    apply Submodule.sum_mem
    intro α _
    have h1 : (fun z : F => b.repr (T 0 z) α) ∈ reedMuller F 1 := by
      let l : F →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply α).comp (b.repr.toLinearMap.comp (T 0))
      exact linearMap_mem_reedMuller (le_refl 1) l
    have h2 : (fun z : F => (φ.comp (LinearMap.mulLeft (ZMod 2) (b α)))
        (∏ i : Fin d, T i.succ z)) ∈ reedMuller F d :=
      ih (fun i => T i.succ) (φ.comp (LinearMap.mulLeft (ZMod 2) (b α)))
    have hmul := reedMuller_mul_mem h1 h2
    rwa [add_comm] at hmul

/-- For `1 ≤ k` and every moment order `0 ≤ j ≤ 2^k - 2`, every `ZMod 2`-coordinate function
`z ↦ φ (z ^ j)` belongs to `reedMuller F (k - 1)`. -/
theorem coord_pow_mem_reedMuller {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ 2 ^ k - 2) (φ : F →ₗ[ZMod 2] ZMod 2) :
    (fun z : F => φ (z ^ j)) ∈ reedMuller F (k - 1) := by
  have : CharP F 2 := charP_two_of_algebra_zmod_two
  have hlt : j < 2 ^ k := by
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  let S := bitSupport k j
  have hcard : S.card ≤ k - 1 := card_bitSupport_le hk hj
  let e : Fin S.card ≃ S := S.equivFin.symm
  let T : Fin S.card → (F →ₗ[ZMod 2] F) := fun i => frobeniusPowLinear F (e i).val
  have hpow : ∀ z : F, z ^ j = ∏ i : Fin S.card, T i z := by
    intro z
    calc z ^ j = z ^ (∑ s ∈ S, 2 ^ (s : ℕ)) := by rw [sum_pow_two_bitSupport hlt]
      _ = ∏ s ∈ S, z ^ (2 ^ (s : ℕ)) := Finset.prod_pow_eq_pow_sum S _ z |>.symm
      _ = ∏ s : S, z ^ (2 ^ (s.val : ℕ)) := (Finset.prod_coe_sort S _).symm
      _ = ∏ i : Fin S.card, T i z := (Equiv.prod_comp e (fun s : S => z ^ (2 ^ (s.val : ℕ)))).symm
  have heq : (fun z : F => φ (z ^ j)) = fun z : F => φ (∏ i : Fin S.card, T i z) :=
    funext fun z => by rw [hpow z]
  rw [heq]
  exact reedMuller_mono hcard (linearForm_prod_mem_reedMuller S.card T φ)

/-- Dual inclusion `C^⊥ ⊆ RM(k - 1, m)` for extended primitive narrow-sense binary BCH codes:
for `1 ≤ k` and `2 * t ≤ 2^k`, `dualCode (EBCH F t) ≤ reedMuller F (k - 1)`. -/
theorem dualCode_EBCH_le_reedMuller {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] [CharP F 2]
    {k t : ℕ} (hk : 1 ≤ k) (htk : 2 * t ≤ 2 ^ k) :
    dualCode (EBCH F t) ≤ reedMuller F (k - 1) := by
  let H : Submodule (ZMod 2) (F → ZMod 2) :=
    Submodule.span (ZMod 2) {h | ∃ j ≤ 2 * t - 2, ∃ φ : F →ₗ[ZMod 2] ZMod 2,
      h = fun z : F => φ (z ^ j)}
  have hEBCH_eq : EBCH F t = dualCode H := by
    ext c
    constructor
    · intro hc h hh
      induction hh using Submodule.span_induction with
      | mem h hh =>
        obtain ⟨j, hj, φ, rfl⟩ := hh
        have hmom : ∑ z : F, c z • z ^ j = 0 := by
          rw [← ebchMoment_eq_sum_smul]
          exact hc j hj
        have hφ := congrArg φ hmom
        rw [map_sum, map_zero] at hφ
        unfold dotProd
        rw [← hφ]
        apply Finset.sum_congr rfl
        intro z _
        rw [map_smul, smul_eq_mul, mul_comm]
      | zero => simp [dotProd]
      | add h₁ h₂ _ _ ih₁ ih₂ =>
        simp only [dotProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        change dotProd c h₁ + dotProd c h₂ = 0
        rw [ih₁, ih₂, add_zero]
      | smul a h _ ih =>
        simp only [dotProd, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
        change a * dotProd c h = 0
        rw [ih, mul_zero]
    · intro hc j hj
      rw [ebchMoment_eq_sum_smul]
      let b := Module.finBasis (ZMod 2) F
      rw [← b.sum_repr (∑ z : F, c z • z ^ j)]
      apply Finset.sum_eq_zero
      intro α _
      let φ : F →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply α).comp b.repr.toLinearMap
      have hφ_mem : (fun z : F => φ (z ^ j)) ∈ H :=
        Submodule.subset_span ⟨j, hj, φ, rfl⟩
      have hdot : dotProd (fun z : F => φ (z ^ j)) c = 0 := by
        rw [dotProd_comm]
        exact hc _ hφ_mem
      have hcoord : b.repr (∑ z : F, c z • z ^ j) α = 0 := by
        change φ (∑ z : F, c z • z ^ j) = 0
        rw [map_sum]
        rw [← hdot]
        unfold dotProd
        apply Finset.sum_congr rfl
        intro z _
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [hcoord, zero_smul]
  have hH_le : H ≤ reedMuller F (k - 1) := by
    rw [Submodule.span_le]
    rintro h ⟨j, hj, φ, rfl⟩
    exact coord_pow_mem_reedMuller hk (by omega) φ
  rw [hEBCH_eq, dualCode_dualCode]
  exact hH_le

/-- Primal Reed-Muller inclusion `RM(m - k, m) ⊆ EBCH F t`: deduced directly from
`dualCode (EBCH F t) ≤ reedMuller F (k - 1)` and Reed-Muller orthogonality. -/
theorem reedMuller_le_EBCH {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] [CharP F 2]
    {m k t : ℕ} (hcard : Fintype.card F = 2 ^ m)
    (hk : 1 ≤ k) (hkm : k ≤ m) (htk : 2 * t ≤ 2 ^ k) :
    reedMuller F (m - k) ≤ EBCH F t := by
  have hfinrank : Module.finrank (ZMod 2) F = m := finrank_zmod_two_eq hcard
  have hdual_le : dualCode (EBCH F t) ≤ reedMuller F (k - 1) :=
    dualCode_EBCH_le_reedMuller hk htk
  have horth : reedMuller F (m - k) ≤ dualCode (reedMuller F (k - 1)) := by
    intro c hc h hh
    unfold dotProd
    have hlt : (m - k) + (k - 1) < Module.finrank (ZMod 2) F := by omega
    exact reedMuller_orthogonal hlt hc hh
  calc reedMuller F (m - k)
      ≤ dualCode (reedMuller F (k - 1)) := horth
    _ ≤ dualCode (dualCode (EBCH F t)) := dualCode_antitone hdual_le
    _ = EBCH F t := dualCode_dualCode (EBCH F t)

/-! ## Section 6: Theorem 1 (Heninger-Rains-Sloane Conjecture 2) -/

/-- **Theorem 1 (Heninger-Rains-Sloane Conjecture 2, arbitrary finite field of size `2^m`):**
For every `m ≥ 1`, every `1 ≤ t ≤ 2^(m-1)` (equivalently `2 * t ≤ 2^m`), and every finite
field `F` of cardinality `2^m`, let `d' = 2^k` be the smallest power of `2` at least `2 * t`
(`k = Nat.clog 2 (2 * t)`). Then:
1. `W_C(X) ≡ (1 + X^{d'})^{2^m / d'} (mod 2^{m - k + 1})` coefficientwise and in `ℤ[[X]]`,
2. `W_C(X) ∈ P_{2^m / d'}`, i.e., `∃ g : PowerSeries ℤ, constantCoeff g = 1 ∧ g ^ (2^m / d') = W_C(X)`. -/
theorem EBCH_congruence_and_root {F : Type*} [Field F] [Fintype F]
    {m t : ℕ} (ht : 1 ≤ t) (htm : 2 * t ≤ 2 ^ m)
    (hcard : Fintype.card F = 2 ^ m) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (1 ≤ k ∧ k ≤ m ∧ 2 ^ (k - 1) < 2 * t ∧ 2 * t ≤ d' ∧ 2 ^ m / d' = 2 ^ (m - k)) ∧
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d') (weightSeries (EBCHSet F t)) := by
  intro k d'
  have hspec := clog_two_mul_spec ht htm
  obtain ⟨hk1, hkm, hprev, htk, hdiv⟩ := hspec
  have : CharP F 2 := charP_two_of_card_two_pow hcard
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hfinrank : Module.finrank (ZMod 2) F = m := finrank_zmod_two_eq hcard
  have hsub : reedMuller F (m - k) ≤ EBCH F t :=
    reedMuller_le_EBCH hcard hk1 hkm htk
  have hthm2 := translation_invariant_congruence_and_root
    (V := F) (EBCHSet F t) (m - k) m hfinrank (Nat.sub_le m k)
    (fun a c hc => EBCH_translate t a hc) (fun c hc => hsub hc)
  have hsub_sub : m - (m - k) = k := by omega
  rw [hsub_sub] at hthm2
  refine ⟨⟨hk1, hkm, hprev, htk, hdiv⟩, ?_, ?_, ?_⟩
  · rw [hdiv]; exact hthm2.2.1
  · rw [hdiv]; exact hthm2.2.2.1
  · rw [hdiv]; exact hthm2.2.2.2

/-- Explicit cyclic parity-extension version of Theorem 1: for any primitive element `α : Fˣ`
of order `2^m - 1`, the weight enumerator of `extendedCyclicBCH α (2^m - 1) t` satisfies
both the exact congruence modulo `2^(m - k + 1)` and `W_C ∈ P_{2^m / d'}`. -/
theorem extendedCyclicBCH_congruence_and_root {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m t : ℕ} (ht : 1 ≤ t) (htm : 2 * t ≤ 2 ^ m)
    (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (extendedCyclicBCH α (2 ^ m - 1) t :
            Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) -
          (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (extendedCyclicBCH α (2 ^ m - 1) t :
          Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) -
        (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d')
      (weightSeries (extendedCyclicBCH α (2 ^ m - 1) t :
        Set (Option (Fin (2 ^ m - 1)) → ZMod 2))) := by
  intro k d'
  rw [weightSeries_extendedCyclicBCH_eq_EBCH hcard α hα t]
  have h := EBCH_congruence_and_root ht htm hcard
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end HeningerRainsSloane
