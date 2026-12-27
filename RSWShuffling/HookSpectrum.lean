module

public import RSWShuffling.PairSpaces
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Hook Eigenvalue Recurrence and Simplicity on `U` and `W`

Using only the group-algebra identities `hook_factor_tn` and `hook_intertwine_tn`
proved in `RSWShuffling.ForwardCommute`, this module proves directly (without general
Young tableaux or Specht-module theory) that:
- on `U_n ⊂ V^+` (`n ≥ 4`), for every `3 ≤ a < n`, `wVec n` is an eigenvector of
  `A_op n 1 _ (hookPartition n a _ _)` with exact eigenvalue `muU n (n - a)`, and its
  eigenspace in `U_n` is simple (`ℝ • wVec n`);
- on `W_n ⊂ V^-` (`n ≥ 3`), for every `2 ≤ a < n`, `gVec n` is an eigenvector of
  `A_op n (-1) _ (hookPartition n a _ _)` with exact eigenvalue `muW n (n - a)`, and its
  eigenspace in `W_n` is simple (`ℝ • gVec n`).
-/

namespace RSWShuffling

open Finset BigOperators

/-! ### Generic Rayleigh-Quotient Bridge for Finite-Dimensional Symmetric Operators -/

lemma rayleigh_le_of_eig_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (ι → ℝ)) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hS : ∀ x ∈ S, T x ∈ S)
    (hsym : ∀ x y : ι → ℝ, (∑ i, T x i * y i) = ∑ i, x i * T y i)
    (C : ℝ)
    (heig : ∀ (μ : ℝ) (v : ι → ℝ), v ∈ S → v ≠ 0 → T v = μ • v → μ ≤ C) :
    ∀ x ∈ S, (∑ i, x i * T x i) ≤ C * (∑ i, x i * x i) := by
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let S' : Submodule ℝ (EuclideanSpace ℝ ι) := S.map e.toLinearMap
  let T' : S' →ₗ[ℝ] S' :=
    { toFun := fun x =>
        ⟨e (T (e.symm x.1)), by
          rcases Submodule.mem_map.mp x.2 with ⟨u, hu, hux⟩
          refine Submodule.mem_map.mpr ⟨T u, hS u hu, ?_⟩
          have hu' : e.symm x.1 = u := by rw [← hux]; exact e.symm_apply_apply u
          rw [hu']; rfl⟩
      map_add' := fun x y => by apply Subtype.ext; simp
      map_smul' := fun c x => by apply Subtype.ext; simp }
  have hinner : ∀ u v : EuclideanSpace ℝ ι,
      @inner ℝ _ _ u v = ∑ i, u i * v i := by
    intro u v
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hT'_sym : T'.IsSymmetric := by
    intro x y
    change @inner ℝ _ _ (e (T (e.symm x.1))) y.1 = @inner ℝ _ _ x.1 (e (T (e.symm y.1)))
    rw [hinner, hinner]
    exact hsym (e.symm x.1) (e.symm y.1)
  let d := Module.finrank ℝ S'
  let b := hT'_sym.eigenvectorBasis (n := d) rfl
  let ev := hT'_sym.eigenvalues (n := d) rfl
  have hev_le : ∀ j : Fin d, ev j ≤ C := by
    intro j
    have hve := hT'_sym.hasEigenvector_eigenvectorBasis (n := d) rfl j
    have hmem : e.symm (b j).1 ∈ S := by
      rcases Submodule.mem_map.mp (b j).2 with ⟨u, hu, hux⟩
      have : e.symm (b j).1 = u := by rw [← hux]; exact e.symm_apply_apply u
      rwa [this]
    have hne : e.symm (b j).1 ≠ 0 := by
      intro h0
      apply hve.2
      apply Subtype.ext
      have := congrArg e h0
      simpa using this
    have heq : T (e.symm (b j).1) = ev j • e.symm (b j).1 := by
      have h1 : (T' (b j)).1 = ev j • (b j).1 := congrArg Subtype.val hve.apply_eq_smul
      have h2 := congrArg e.symm h1
      simpa [T'] using h2
    exact heig (ev j) (e.symm (b j).1) hmem hne heq
  intro x hx
  let x' : S' := ⟨e x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have h1 : (∑ i, x i * T x i) = @inner ℝ S' _ x' (T' x') := by
    change (∑ i, x i * T x i) = @inner ℝ _ _ x'.1 (T' x').1
    rw [hinner]
    rfl
  have h2 : (∑ i, x i * x i) = @inner ℝ S' _ x' x' := by
    change (∑ i, x i * x i) = @inner ℝ _ _ x'.1 x'.1
    rw [hinner]
    rfl
  rw [h1, h2]
  have hx_repr : x' = ∑ j : Fin d, @inner ℝ S' _ (b j) x' • b j := (b.sum_repr' x').symm
  have hTx_repr : T' x' = ∑ j : Fin d, (ev j * @inner ℝ S' _ (b j) x') • b j := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, (hT'_sym.hasEigenvector_eigenvectorBasis (n := d) rfl j).apply_eq_smul,
      smul_smul, mul_comm]
    simp [ev, b]
  have hL : @inner ℝ S' _ x' (T' x') = ∑ j : Fin d, ev j * (@inner ℝ S' _ (b j) x') ^ 2 := by
    rw [hTx_repr, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change @inner ℝ (EuclideanSpace ℝ ι) _ x'.1 ((ev j * @inner ℝ S' _ (b j) x') • (b j).1) = _
    rw [real_inner_smul_right]
    have hcomm : @inner ℝ (EuclideanSpace ℝ ι) _ x'.1 (b j).1 = @inner ℝ S' _ (b j) x' :=
      real_inner_comm (b j).1 x'.1
    rw [hcomm]; ring
  have hR : @inner ℝ S' _ x' x' = ∑ j : Fin d, (@inner ℝ S' _ (b j) x') ^ 2 := by
    conv_lhs => rhs; rw [hx_repr]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change @inner ℝ (EuclideanSpace ℝ ι) _ x'.1 (@inner ℝ S' _ (b j) x' • (b j).1) = _
    rw [real_inner_smul_right]
    have hcomm : @inner ℝ (EuclideanSpace ℝ ι) _ x'.1 (b j).1 = @inner ℝ S' _ (b j) x' :=
      real_inner_comm (b j).1 x'.1
    rw [hcomm]; ring
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (hev_le j) (sq_nonneg _)

lemma rayleigh_lt_of_eig_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (ι → ℝ)) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hS : ∀ x ∈ S, T x ∈ S)
    (hsym : ∀ x y : ι → ℝ, (∑ i, T x i * y i) = ∑ i, x i * T y i)
    (C : ℝ)
    (heig : ∀ (μ : ℝ) (v : ι → ℝ), v ∈ S → v ≠ 0 → T v = μ • v → μ < C) :
    ∀ x ∈ S, x ≠ 0 → (∑ i, x i * T x i) < C * (∑ i, x i * x i) := by
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let S' : Submodule ℝ (EuclideanSpace ℝ ι) := S.map e.toLinearMap
  let T' : S' →ₗ[ℝ] S' :=
    { toFun := fun x =>
        ⟨e (T (e.symm x.1)), by
          rcases Submodule.mem_map.mp x.2 with ⟨u, hu, hux⟩
          refine Submodule.mem_map.mpr ⟨T u, hS u hu, ?_⟩
          have hu' : e.symm x.1 = u := by rw [← hux]; exact e.symm_apply_apply u
          rw [hu']; rfl⟩
      map_add' := fun x y => by apply Subtype.ext; simp
      map_smul' := fun c x => by apply Subtype.ext; simp }
  have hinner : ∀ u v : EuclideanSpace ℝ ι,
      @inner ℝ _ _ u v = ∑ i, u i * v i := by
    intro u v
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hT'_sym : T'.IsSymmetric := by
    intro x y
    change @inner ℝ _ _ (e (T (e.symm x.1))) y.1 = @inner ℝ _ _ x.1 (e (T (e.symm y.1)))
    rw [hinner, hinner]
    exact hsym (e.symm x.1) (e.symm y.1)
  let d := Module.finrank ℝ S'
  let b := hT'_sym.eigenvectorBasis (n := d) rfl
  let ev := hT'_sym.eigenvalues (n := d) rfl
  have hev_lt : ∀ j : Fin d, ev j < C := by
    intro j
    have hve := hT'_sym.hasEigenvector_eigenvectorBasis (n := d) rfl j
    have hmem : e.symm (b j).1 ∈ S := by
      rcases Submodule.mem_map.mp (b j).2 with ⟨u, hu, hux⟩
      have : e.symm (b j).1 = u := by rw [← hux]; exact e.symm_apply_apply u
      rwa [this]
    have hne : e.symm (b j).1 ≠ 0 := by
      intro h0
      apply hve.2
      apply Subtype.ext
      have := congrArg e h0
      simpa using this
    have heq : T (e.symm (b j).1) = ev j • e.symm (b j).1 := by
      have h1 : (T' (b j)).1 = ev j • (b j).1 := congrArg Subtype.val hve.apply_eq_smul
      have h2 := congrArg e.symm h1
      simpa [T'] using h2
    exact heig (ev j) (e.symm (b j).1) hmem hne heq
  intro x hx hx0
  let x' : S' := ⟨e x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have h1 : (∑ i, x i * T x i) = @inner ℝ S' _ x' (T' x') := by
    change (∑ i, x i * T x i) = @inner ℝ _ _ x'.1 (T' x').1
    rw [hinner]; rfl
  have h2 : (∑ i, x i * x i) = @inner ℝ S' _ x' x' := by
    change (∑ i, x i * x i) = @inner ℝ _ _ x'.1 x'.1
    rw [hinner]; rfl
  rw [h1, h2]
  have hx_repr : x' = ∑ j : Fin d, @inner ℝ S' _ (b j) x' • b j := (b.sum_repr' x').symm
  have hTx_repr : T' x' = ∑ j : Fin d, (ev j * @inner ℝ S' _ (b j) x') • b j := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, (hT'_sym.hasEigenvector_eigenvectorBasis (n := d) rfl j).apply_eq_smul,
      smul_smul, mul_comm]
    simp [ev, b]
  have hL : @inner ℝ S' _ x' (T' x') = ∑ j : Fin d, ev j * (@inner ℝ S' _ (b j) x') ^ 2 := by
    rw [hTx_repr, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change @inner ℝ (EuclideanSpace ℝ ι) _ x'.1 ((ev j * @inner ℝ S' _ (b j) x') • (b j).1) = _
    rw [real_inner_smul_right]
    have hcomm : @inner ℝ (EuclideanSpace ℝ ι) _ x'.1 (b j).1 = @inner ℝ S' _ (b j) x' :=
      real_inner_comm (b j).1 x'.1
    rw [hcomm]; ring
  have hR : @inner ℝ S' _ x' x' = ∑ j : Fin d, (@inner ℝ S' _ (b j) x') ^ 2 := by
    conv_lhs => rhs; rw [hx_repr]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change @inner ℝ (EuclideanSpace ℝ ι) _ x'.1 (@inner ℝ S' _ (b j) x' • (b j).1) = _
    rw [real_inner_smul_right]
    have hcomm : @inner ℝ (EuclideanSpace ℝ ι) _ x'.1 (b j).1 = @inner ℝ S' _ (b j) x' :=
      real_inner_comm (b j).1 x'.1
    rw [hcomm]; ring
  have hex : ∃ j : Fin d, @inner ℝ S' _ (b j) x' ≠ 0 := by
    by_contra hall
    push Not at hall
    have hx'0 : x' = 0 := by
      rw [hx_repr]
      exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
    apply hx0
    have hval : e x = 0 := congrArg Subtype.val hx'0
    exact e.injective (by simpa using hval)
  rcases hex with ⟨j0, hj0⟩
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hev_lt j).le (sq_nonneg _)) ?_
  refine ⟨j0, Finset.mem_univ j0, ?_⟩
  exact mul_lt_mul_of_pos_right (hev_lt j0) (sq_pos_of_ne_zero hj0)

/-! ### Exact Closed-Form Recurrences for Hook Eigenvalues -/

/-- Upper bound sequence `E2 n k = C(n - 3, k) * (n + 2)_k` on `V_0(n) ∩ {q1}⊥`. -/
def E2Seq (n k : ℕ) : ℕ :=
  (n - 3).choose k * (n + 2).descFactorial k

/-- Upper bound sequence `E3 n k = C(n - 4, k) * (n + 3)_k` on `V_0(n) ∩ {q1, q2}⊥`. -/
def E3Seq (n k : ℕ) : ℕ :=
  (n - 4).choose k * (n + 3).descFactorial k

/-- Exact eigenvalue of `R_hook ℝ n k` on `wVec n ∈ U_n` (`n ≥ 4`). -/
def muU (n k : ℕ) : ℕ :=
  (n - 4).choose k * (n + 2).descFactorial k +
    if k = 0 then 0 else 4 * (n - 4).choose (k - 1) * (n + 1).descFactorial (k - 1)

/-- Exact eigenvalue of `R_hook ℝ n k` on `gVec n ∈ W_n` (`n ≥ 3`). -/
def muW (n k : ℕ) : ℕ :=
  (n - 3).choose k * (n + 1).descFactorial k +
    if k = 0 then 0 else (n - 3).choose (k - 1) * n.descFactorial (k - 1)

lemma choose_desc_recurrence (a b k : ℕ) (hk : 1 ≤ k) (hb : k ≤ b + 1) :
    (((a + 1).choose k * (b + 1).descFactorial k : ℕ) : ℝ) =
      ((a.choose k * b.descFactorial k : ℕ) : ℝ) +
      ((a + b + 2 - k : ℤ) : ℝ) * ((a.choose (k - 1) * b.descFactorial (k - 1) : ℕ) : ℝ) := by
  by_cases hka : k ≤ a + 1
  · have h1 : (a + 1).choose k * k = (a + 1) * a.choose (k - 1) := by
      cases k with
      | zero => omega
      | succ j =>
        simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq a j).symm
    have h2 : a.choose k * k = (a + 1 - k) * a.choose (k - 1) := by
      cases k with
      | zero => omega
      | succ j =>
        have := Nat.choose_succ_right_eq a j
        simpa [Nat.succ_sub_one, mul_comm] using this
    have h3 : (b + 1).descFactorial k = (b + 1) * b.descFactorial (k - 1) := by
      cases k with
      | zero => omega
      | succ j => exact Nat.succ_descFactorial_succ b j
    have h4 : b.descFactorial k = (b + 1 - k) * b.descFactorial (k - 1) := by
      cases k with
      | zero => omega
      | succ j =>
        rw [Nat.descFactorial_succ]
        simp
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hk0
    have h1R : ((a + 1).choose k : ℝ) * (k : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.choose (k - 1) : ℝ) := by
      exact_mod_cast h1
    have h2R : (a.choose k : ℝ) * (k : ℝ) = ((a + 1 - k : ℕ) : ℝ) * (a.choose (k - 1) : ℝ) := by
      exact_mod_cast h2
    have h3R : ((b + 1).descFactorial k : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.descFactorial (k - 1) : ℝ) := by
      exact_mod_cast h3
    have h4R : (b.descFactorial k : ℝ) = ((b + 1 - k : ℕ) : ℝ) * (b.descFactorial (k - 1) : ℝ) := by
      exact_mod_cast h4
    have hsub1 : ((a + 1 - k : ℕ) : ℝ) = (a : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub hka]; push_cast; ring
    have hsub2 : ((b + 1 - k : ℕ) : ℝ) = (b : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub hb]; push_cast; ring
    have hsub3 : ((a + b + 2 - k : ℤ) : ℝ) = (a : ℝ) + (b : ℝ) + 2 - (k : ℝ) := by
      push_cast; ring
    push_cast
    calc ((a + 1).choose k : ℝ) * ((b + 1).descFactorial k : ℝ) * (k : ℝ)
        = (((a + 1).choose k : ℝ) * (k : ℝ)) * ((b + 1).descFactorial k : ℝ) := by ring
      _ = ((a + 1 : ℕ) : ℝ) * (a.choose (k - 1) : ℝ) *
            (((b + 1 : ℕ) : ℝ) * (b.descFactorial (k - 1) : ℝ)) := by rw [h1R, h3R]
      _ = (((a : ℝ) + 1 - (k : ℝ)) * ((b : ℝ) + 1 - (k : ℝ)) +
            ((a : ℝ) + (b : ℝ) + 2 - (k : ℝ)) * (k : ℝ)) *
            ((a.choose (k - 1) : ℝ) * (b.descFactorial (k - 1) : ℝ)) := by push_cast; ring
      _ = ((((a + 1 - k : ℕ) : ℝ) * (a.choose (k - 1) : ℝ)) *
            (((b + 1 - k : ℕ) : ℝ) * (b.descFactorial (k - 1) : ℝ))) +
          ((a + b + 2 - k : ℤ) : ℝ) * ((a.choose (k - 1) : ℝ) * (b.descFactorial (k - 1) : ℝ)) *
            (k : ℝ) := by rw [hsub1, hsub2, hsub3]; ring
      _ = ((a.choose k : ℝ) * (b.descFactorial k : ℝ) +
            ((a + b + 2 - k : ℤ) : ℝ) * ((a.choose (k - 1) : ℝ) * (b.descFactorial (k - 1) : ℝ))) *
            (k : ℝ) := by rw [← h2R, ← h4R]; ring
      _ = ((a.choose k : ℝ) * (b.descFactorial k : ℝ) +
            ((a : ℝ) + (b : ℝ) + 2 - (k : ℝ)) * ((a.choose (k - 1) : ℝ) * (b.descFactorial (k - 1) : ℝ))) *
            (k : ℝ) := by rw [hsub3]
  · have hc1 : (a + 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc2 : a.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc3 : a.choose (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc1, hc2, hc3]

lemma E2Seq_rec (m k : ℕ) (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    (E2Seq (m + 1) k : ℝ) =
      (E2Seq m k : ℝ) + ((2 * m + 1 - k : ℤ) : ℝ) * (E2Seq m (k - 1) : ℝ) := by
  unfold E2Seq
  have ha : m + 1 - 3 = (m - 3) + 1 := by omega
  have hb : m + 1 + 2 = (m + 2) + 1 := by omega
  rw [ha, hb]
  have h := choose_desc_recurrence (m - 3) (m + 2) k hk1 (by omega)
  have hsum : (((m - 3 : ℕ) + (m + 2) + 2 - k : ℤ) : ℝ) = ((2 * m + 1 - k : ℤ) : ℝ) := by
    have : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
    push_cast [this]; ring
  simpa [hsum] using h

lemma E3Seq_rec (m k : ℕ) (hm : 4 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    (E3Seq (m + 1) k : ℝ) =
      (E3Seq m k : ℝ) + ((2 * m + 1 - k : ℤ) : ℝ) * (E3Seq m (k - 1) : ℝ) := by
  unfold E3Seq
  have ha : m + 1 - 4 = (m - 4) + 1 := by omega
  have hb : m + 1 + 3 = (m + 3) + 1 := by omega
  rw [ha, hb]
  have h := choose_desc_recurrence (m - 4) (m + 3) k hk1 (by omega)
  have hsum : (((m - 4 : ℕ) + (m + 3) + 2 - k : ℤ) : ℝ) = ((2 * m + 1 - k : ℤ) : ℝ) := by
    have : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
    push_cast [this]; ring
  simpa [hsum] using h

lemma muU_rec (m k : ℕ) (hm : 4 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    (muU (m + 1) k : ℝ) =
      (muU m k : ℝ) + ((2 * m - k : ℤ) : ℝ) * (muU m (k - 1) : ℝ) := by
  unfold muU
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ite_false]
  have ha : m + 1 - 4 = (m - 4) + 1 := by omega
  have hb1 : m + 1 + 2 = (m + 2) + 1 := by omega
  have hb2 : m + 1 + 1 = (m + 1) + 1 := by omega
  rw [ha, hb1, hb2]
  have hA := choose_desc_recurrence (m - 4) (m + 2) k hk1 (by omega)
  have hsumA : ((((m - 4 : ℕ) : ℤ) + ((m + 2 : ℕ) : ℤ) + 2 - (k : ℤ) : ℤ) : ℝ) = ((2 * m - k : ℤ) : ℝ) := by
    have : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
    push_cast [this]; ring
  rw [hsumA] at hA
  by_cases hk2 : k = 1
  · subst hk2
    simp only [Nat.sub_self, ite_true, Nat.choose_zero_right, Nat.descFactorial_zero,
      mul_one, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hA ⊢
    linarith
  · have hk2' : 1 ≤ k - 1 := by omega
    have hkm1 : k - 1 ≠ 0 := by omega
    simp only [hkm1, ite_false]
    have hB := choose_desc_recurrence (m - 4) (m + 1) (k - 1) hk2' (by omega)
    have hsumB : ((((m - 4 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + 2 - ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((2 * m - k : ℤ) : ℝ) := by
      have h1 : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
      have h2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      push_cast [h1, h2]; ring
    rw [hsumB] at hB
    push_cast at hA hB ⊢
    linarith

lemma muW_rec (m k : ℕ) (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    (muW (m + 1) k : ℝ) =
      (muW m k : ℝ) + ((2 * m - k : ℤ) : ℝ) * (muW m (k - 1) : ℝ) := by
  unfold muW
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ite_false]
  have ha : m + 1 - 3 = (m - 3) + 1 := by omega
  have hb1 : m + 1 + 1 = (m + 1) + 1 := by omega
  rw [ha, hb1]
  have hA := choose_desc_recurrence (m - 3) (m + 1) k hk1 (by omega)
  have hsumA : ((((m - 3 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + 2 - (k : ℤ) : ℤ) : ℝ) = ((2 * m - k : ℤ) : ℝ) := by
    have : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
    push_cast [this]; ring
  rw [hsumA] at hA
  by_cases hk2 : k = 1
  · subst hk2
    simp only [Nat.sub_self, ite_true, Nat.choose_zero_right, Nat.descFactorial_zero,
      mul_one, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hA ⊢
    linarith
  · have hk2' : 1 ≤ k - 1 := by omega
    have hkm1 : k - 1 ≠ 0 := by omega
    simp only [hkm1, ite_false]
    have hB := choose_desc_recurrence (m - 3) m (k - 1) hk2' (by omega)
    have hsumB : ((((m - 3 : ℕ) : ℤ) + (m : ℤ) + 2 - ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((2 * m - k : ℤ) : ℝ) := by
      have h1 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
      have h2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      push_cast [h1, h2]; ring
    rw [hsumB] at hB
    push_cast at hA hB ⊢
    linarith

lemma E3Seq_step_lt_muU (m k : ℕ) (hm : 4 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m - 2) :
    (E3Seq m k : ℝ) + ((m + 2 - k : ℤ) : ℝ) * (E3Seq m (k - 1) : ℝ) < (muU (m + 1) k : ℝ) := by
  unfold E3Seq muU
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ite_false]
  have ha : m + 1 - 4 = (m - 4) + 1 := by omega
  have hb1 : m + 1 + 2 = m + 3 := by omega
  have hb2 : m + 1 + 1 = m + 2 := by omega
  rw [ha, hb1, hb2]
  have hchoose : ((m - 4) + 1).choose k = (m - 4).choose k + (m - 4).choose (k - 1) := by
    cases k with
    | zero => omega
    | succ j => rw [Nat.choose_succ_succ, add_comm]; rfl
  have hdesc : (m + 3).descFactorial k = (m + 4 - k) * (m + 3).descFactorial (k - 1) := by
    cases k with
    | zero => omega
    | succ j => rw [Nat.descFactorial_succ]; simp
  have hpos2 : 0 < 4 * ((m - 4) + 1).choose (k - 1) * (m + 2).descFactorial (k - 1) := by
    have hc : 0 < ((m - 4) + 1).choose (k - 1) := Nat.choose_pos (by omega)
    have hd : 0 < (m + 2).descFactorial (k - 1) := Nat.descFactorial_pos.mpr (by omega)
    positivity
  have hpos2R : (0 : ℝ) < (4 * ((m - 4) + 1).choose (k - 1) * (m + 2).descFactorial (k - 1) : ℕ) := by
    exact_mod_cast hpos2
  have hnn1 : (0 : ℝ) ≤ 2 * (((m - 4).choose (k - 1) * (m + 3).descFactorial (k - 1) : ℕ) : ℝ) := by
    positivity
  have hsub : ((m + 4 - k : ℕ) : ℝ) = (m : ℝ) + 4 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsub' : ((m + 2 - k : ℤ) : ℝ) = (m : ℝ) + 2 - (k : ℝ) := by push_cast; ring
  have hdiff : ((muU (m + 1) k : ℕ) : ℝ) -
      ((E3Seq m k : ℝ) + ((m + 2 - k : ℤ) : ℝ) * (E3Seq m (k - 1) : ℝ)) =
      2 * (((m - 4).choose (k - 1) * (m + 3).descFactorial (k - 1) : ℕ) : ℝ) +
      ((4 * ((m - 4) + 1).choose (k - 1) * (m + 2).descFactorial (k - 1) : ℕ) : ℝ) := by
    unfold muU E3Seq
    simp only [hk0, ite_false, ha, hb1, hb2]
    rw [hchoose, add_mul, hdesc]
    push_cast [hsub, hsub']
    ring
  unfold muU E3Seq at hdiff
  simp only [hk0, ite_false, ha, hb1, hb2] at hdiff
  linarith

lemma E2Seq_step_lt_muW (m k : ℕ) (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (E2Seq m k : ℝ) + ((m - k : ℤ) : ℝ) * (E2Seq m (k - 1) : ℝ) < (muW (m + 1) k : ℝ) := by
  unfold E2Seq muW
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ite_false]
  have ha : m + 1 - 3 = (m - 3) + 1 := by omega
  have hb1 : m + 1 + 1 = m + 2 := by omega
  rw [ha, hb1]
  have hchoose : ((m - 3) + 1).choose k = (m - 3).choose k + (m - 3).choose (k - 1) := by
    cases k with
    | zero => omega
    | succ j => rw [Nat.choose_succ_succ, add_comm]; rfl
  have hdesc : (m + 2).descFactorial k = (m + 3 - k) * (m + 2).descFactorial (k - 1) := by
    cases k with
    | zero => omega
    | succ j => rw [Nat.descFactorial_succ]; simp
  have hpos2 : 0 < ((m - 3) + 1).choose (k - 1) * (m + 1).descFactorial (k - 1) := by
    have hc : 0 < ((m - 3) + 1).choose (k - 1) := Nat.choose_pos (by omega)
    have hd : 0 < (m + 1).descFactorial (k - 1) := Nat.descFactorial_pos.mpr (by omega)
    positivity
  have hpos2R : (0 : ℝ) < (((m - 3) + 1).choose (k - 1) * (m + 1).descFactorial (k - 1) : ℕ) := by
    exact_mod_cast hpos2
  have hnn1 : (0 : ℝ) ≤ 3 * (((m - 3).choose (k - 1) * (m + 2).descFactorial (k - 1) : ℕ) : ℝ) := by
    positivity
  have hsub : ((m + 3 - k : ℕ) : ℝ) = (m : ℝ) + 3 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsub' : ((m - k : ℤ) : ℝ) = (m : ℝ) - (k : ℝ) := by push_cast; ring
  have hdiff : ((muW (m + 1) k : ℕ) : ℝ) -
      ((E2Seq m k : ℝ) + ((m - k : ℤ) : ℝ) * (E2Seq m (k - 1) : ℝ)) =
      3 * (((m - 3).choose (k - 1) * (m + 2).descFactorial (k - 1) : ℕ) : ℝ) +
      ((((m - 3) + 1).choose (k - 1) * (m + 1).descFactorial (k - 1) : ℕ) : ℝ) := by
    unfold muW E2Seq
    simp only [hk0, ite_false, ha, hb1]
    rw [hchoose, add_mul, hdesc]
    push_cast [hsub, hsub']
    ring
  unfold muW E2Seq at hdiff
  simp only [hk0, ite_false, ha, hb1] at hdiff
  linarith

lemma muU_pos (n k : ℕ) (hn : 4 ≤ n) (hk : k ≤ n - 3) : 0 < muU n k := by
  unfold muU
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [hk0, ite_false]
    have hc : 0 < (n - 4).choose (k - 1) := Nat.choose_pos (by omega)
    have hd : 0 < (n + 1).descFactorial (k - 1) := Nat.descFactorial_pos.mpr (by omega)
    positivity

lemma muW_pos (n k : ℕ) (hn : 3 ≤ n) (hk : k ≤ n - 2) : 0 < muW n k := by
  unfold muW
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [hk0, ite_false]
    have hc : 0 < (n - 3).choose (k - 1) := Nat.choose_pos (by omega)
    have hd : 0 < n.descFactorial (k - 1) := Nat.descFactorial_pos.mpr (by omega)
    positivity

/-! ### Standard Representation `V_0(n)`: `tElem`, `jmElem`, and `E2`/`E3` Bounds -/

def stdDot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i * y i

lemma stdDot_comm {n : ℕ} (x y : Fin n → ℝ) : stdDot x y = stdDot y x := by
  unfold stdDot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma stdDot_add_left {n : ℕ} (x₁ x₂ y : Fin n → ℝ) :
    stdDot (x₁ + x₂) y = stdDot x₁ y + stdDot x₂ y := by
  simp [stdDot, add_mul, Finset.sum_add_distrib]

lemma stdDot_add_right {n : ℕ} (x y₁ y₂ : Fin n → ℝ) :
    stdDot x (y₁ + y₂) = stdDot x y₁ + stdDot x y₂ := by
  simp [stdDot, mul_add, Finset.sum_add_distrib]

lemma stdDot_smul_left {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    stdDot (c • x) y = c * stdDot x y := by
  simp [stdDot, Finset.mul_sum, mul_assoc]

lemma stdDot_smul_right {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    stdDot x (c • y) = c * stdDot x y := by
  simp [stdDot, Finset.mul_sum]; congr 1; ext i; ring

lemma stdDot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ stdDot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma stdDot_self_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : stdDot x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have h0 : x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp [stdDot]

lemma stdDot_rhoStd_adj {n : ℕ} (w : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    stdDot (rhoStd n w x) y = stdDot x (rhoStd n w⁻¹ y) := by
  unfold stdDot
  change ∑ i : Fin n, x (w⁻¹ i) * y i = ∑ i : Fin n, x i * y ((w⁻¹)⁻¹ i)
  refine Fintype.sum_equiv w⁻¹ _ _ fun i => ?_
  simp

lemma stdDot_evalRep_adj {n : ℕ} (a : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) (x y : Fin n → ℝ) :
    stdDot (evalRep (rhoStd n) a x) y = stdDot x (evalRep (rhoStd n) (starAlg a) y) := by
  simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply]
  have hL : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → (Fin n → ℝ)),
      stdDot (∑ w ∈ s, f w) y = ∑ w ∈ s, stdDot (f w) y := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp [stdDot]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, stdDot_add_left, ih]
  have hR : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → (Fin n → ℝ)),
      stdDot x (∑ w ∈ s, f w) = ∑ w ∈ s, stdDot x (f w) := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp [stdDot]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, stdDot_add_right, ih]
  rw [hL, hR]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun w => ?_
  simp only [Equiv.inv_apply, starAlg_coeff, inv_inv, stdDot_smul_left, stdDot_smul_right,
    stdDot_rhoStd_adj]

lemma evalRep_rhoStd_one {n : ℕ} (v : Fin n → ℝ) :
    evalRep (rhoStd n) (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) v = v := by
  change evalRep (rhoStd n) (MonoidAlgebra.single 1 1) v = v
  rw [evalRep_single, one_smul, map_one]; rfl

lemma evalRep_rhoPair_one {n : ℕ} {eps : ℝ} (heps : eps * eps = 1) (v : PairVec n) :
    evalRep (rhoPair n eps heps) (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) v = v := by
  change evalRep (rhoPair n eps heps) (MonoidAlgebra.single 1 1) v = v
  rw [evalRep_single, one_smul, map_one]; rfl

/-- Linear ramp `q1(i) = 2i - (n - 1)` in `V_0(n)`. -/
def q1Vec (n : ℕ) : Fin n → ℝ := fun i => 2 * (i.val : ℝ) - ((n : ℝ) - 1)

/-- Quadratic vector `q2(i) = 3(2i - (n - 1))^2 - (n^2 - 1)` in `V_0(n)`. -/
def q2Vec (n : ℕ) : Fin n → ℝ :=
  fun i => 3 * (2 * (i.val : ℝ) - ((n : ℝ) - 1)) ^ 2 - ((n : ℝ) ^ 2 - 1)

lemma q1Vec_mem_V0 (n : ℕ) : isInV0 (q1Vec n) := by
  unfold isInV0 q1Vec
  have hrev : ∑ i : Fin n, (2 * (i.val : ℝ) - ((n : ℝ) - 1)) =
      -(∑ i : Fin n, (2 * (i.val : ℝ) - ((n : ℝ) - 1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hlt : i.val + 1 ≤ n := i.isLt
    have hsub : ((n - (i.val + 1) : ℕ) : ℝ) = (n : ℝ) - ((i.val : ℝ) + 1) := by
      rw [Nat.cast_sub hlt]; push_cast; ring
    rw [hsub]; ring
  linarith

lemma q2Vec_mem_V0 (n : ℕ) : isInV0 (q2Vec n) := by
  unfold isInV0 q2Vec
  have h1 : ∀ m : ℕ, ∑ i : Fin m, (i.val : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Fin.sum_univ_castSucc, Fin.val_last]; simp_rw [Fin.val_castSucc]; rw [ih]; push_cast; ring
  have h2 : ∀ m : ℕ, ∑ i : Fin m, (i.val : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Fin.sum_univ_castSucc, Fin.val_last]; simp_rw [Fin.val_castSucc]; rw [ih]; push_cast; ring
  have hexp : ∀ i : Fin n,
      3 * (2 * (i.val : ℝ) - ((n : ℝ) - 1)) ^ 2 - ((n : ℝ) ^ 2 - 1) =
        12 * (i.val : ℝ) ^ 2 - 12 * ((n : ℝ) - 1) * (i.val : ℝ) + (2 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) := by
    intro i; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h1, h2]
  ring

/-- Embed `Fin m → ℝ` into `Fin (m + 1) → ℝ` with `0` at `Fin.last m`. -/
def embedV0 {m : ℕ} (x : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  fun i => if h : i.val < m then x ⟨i.val, h⟩ else 0

/-- The 1D orthogonal complement `L_1` of `embedV0 (V_0(m))` inside `V_0(m + 1)`. -/
def L1Vec (m : ℕ) : Fin (m + 1) → ℝ :=
  fun i => if i.val < m then 1 else -(m : ℝ)

lemma embedV0_castSucc {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    embedV0 x i.castSucc = x i := by
  simp [embedV0, i.isLt]

lemma embedV0_last {m : ℕ} (x : Fin m → ℝ) :
    embedV0 x (Fin.last m) = 0 := by
  simp [embedV0]

lemma stdDot_embedV0 {m : ℕ} (x y : Fin m → ℝ) :
    stdDot (embedV0 x) (embedV0 y) = stdDot x y := by
  unfold stdDot
  rw [Fin.sum_univ_castSucc]
  simp [embedV0_last, embedV0_castSucc]

lemma embedAlg_rhoStd_embedV0 {m : ℕ} (a : MonoidAlgebra ℝ (Equiv.Perm (Fin m)))
    (x : Fin m → ℝ) :
    evalRep (rhoStd (m + 1)) (embedAlg ℝ a) (embedV0 x) =
      embedV0 (evalRep (rhoStd m) a x) := by
  have hperm : ∀ (v : Equiv.Perm (Fin m)) (y : Fin m → ℝ),
      rhoStd (m + 1) (embedPerm v) (embedV0 y) = embedV0 (rhoStd m v y) := by
    intro v y
    funext i
    change embedV0 y ((embedPerm v)⁻¹ i) = embedV0 (fun k => y (v⁻¹ k)) i
    rw [← embedPerm_inv]
    by_cases hi : i.val < m
    · have hi' : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hi', embedPerm_castSucc, embedV0_castSucc, embedV0_castSucc]
    · have hi' : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hi', embedPerm_last, embedV0_last, embedV0_last]
  unfold embedAlg
  rw [evalRep_sum]
  simp_rw [evalRep_single]
  funext i
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hperm]
  by_cases hi : i.val < m
  · have hi' : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
    rw [hi', embedV0_castSucc]
    simp only [embedV0_castSucc, evalRep, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · have hi' : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [hi', embedV0_last]
    simp [embedV0_last]

lemma jmElem_rhoStd_embedV0 {m : ℕ} {x : Fin m → ℝ} (hx : isInV0 x) :
    evalRep (rhoStd (m + 1)) (jmElem ℝ m) (embedV0 x) = ((m : ℝ) - 1) • embedV0 x := by
  unfold jmElem
  rw [evalRep_sum]
  simp_rw [evalRep_single, one_smul]
  funext j
  simp only [LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ i : Fin m, embedV0 x ((Equiv.swap i.castSucc (Fin.last m))⁻¹ j) =
    ((m : ℝ) - 1) * embedV0 x j
  have hinv : ∀ i : Fin m, (Equiv.swap i.castSucc (Fin.last m))⁻¹ =
      Equiv.swap i.castSucc (Fin.last m) := fun i => by rw [Equiv.Perm.inv_def, Equiv.symm_swap]
  simp_rw [hinv]
  by_cases hj : j.val < m
  · let j' : Fin m := ⟨j.val, hj⟩
    have hjeq : j = j'.castSucc := Fin.ext rfl
    rw [hjeq, embedV0_castSucc]
    have hterm : ∀ i : Fin m,
        embedV0 x (Equiv.swap i.castSucc (Fin.last m) j'.castSucc) =
          if i ≠ j' then x j' else 0 := by
      intro i
      by_cases hij : i = j'
      · subst hij; simp [Equiv.swap_apply_left, embedV0_last]
      · have hne1 : j'.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective m h.symm)
        have hne2 : j'.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j'
        rw [ite_eq_left hij, Equiv.swap_apply_of_ne_of_ne hne1 hne2, embedV0_castSucc]
    simp_rw [hterm]
    rw [← Finset.sum_filter (p := fun i => i ≠ j')]
    have hf : Finset.univ.filter (fun i : Fin m => i ≠ j') = Finset.univ.erase j' := by
      ext i; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j'),
      Finset.card_univ, Fintype.card_fin]
    have hm1 : 1 ≤ m := by omega
    rw [Nat.cast_sub hm1]; simp
  · have hjeq : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [hjeq, embedV0_last, mul_zero]
    simp_rw [Equiv.swap_apply_right, embedV0_castSucc]
    exact hx

lemma cPerm_inv_apply {m : ℕ} (k j : Fin (m + 1)) :
    (cPerm k)⁻¹ j =
      if hlt : k < j then ⟨j.val - 1, by omega⟩
      else if _heq : k = j then Fin.last m
      else ⟨j.val, by omega⟩ := by
  apply (cPerm k).injective
  have hcancel : (cPerm k) ((cPerm k)⁻¹ j) = j := (cPerm k).apply_symm_apply j
  rw [hcancel]
  split_ifs with hlt heq
  · have h1 : j.val - 1 < m := by omega
    change j = cPerm k (⟨j.val - 1, h1⟩ : Fin m).castSucc
    rw [cPerm_castSucc, Fin.succAbove_of_le_castSucc]
    · ext; simp; omega
    · show k.val ≤ j.val - 1; omega
  · subst heq; rw [cPerm_last]
  · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have h1 : j.val < m := by omega
    change j = cPerm k (⟨j.val, h1⟩ : Fin m).castSucc
    rw [cPerm_castSucc, Fin.succAbove_of_castSucc_lt]
    · ext; rfl
    · show j.val < k.val; exact hgt

/-- Explicit formula for `(tElem ℝ m) x` at index `j : Fin (m + 1)`. -/
lemma tElem_rhoStd_apply {m : ℕ} (x : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    evalRep (rhoStd (m + 1)) (tElem ℝ m) x j =
      (j.val : ℝ) * (if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0) +
      x (Fin.last m) +
      ((m - j.val : ℕ) : ℝ) * (if h : j.val < m then x ⟨j.val, by omega⟩ else 0) := by
  unfold tElem
  rw [evalRep_sum]
  simp_rw [evalRep_single, one_smul]
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  change ∑ k : Fin (m + 1), x ((cPerm k)⁻¹ j) = _
  have hsplit : (∑ k : Fin (m + 1), x ((cPerm k)⁻¹ j)) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k < j), x ((cPerm k)⁻¹ j)) +
      x ((cPerm j)⁻¹ j) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => j < k), x ((cPerm k)⁻¹ j)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1)))
      (fun k => k < j) (fun k => x ((cPerm k)⁻¹ j))).symm
    rw [h1]
    have h2 : (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ k < j), x ((cPerm k)⁻¹ j)) =
        x ((cPerm j)⁻¹ j) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => j < k), x ((cPerm k)⁻¹ j) := by
      have hmem : j ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ k < j) := by simp
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hle⟩; exact lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hne)
      · intro hgt; exact ⟨ne_of_gt hgt, not_lt_of_gt hgt⟩
    rw [h2, add_assoc]
  rw [hsplit]
  have hA : (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k < j), x ((cPerm k)⁻¹ j)) =
      (j.val : ℝ) * (if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0) := by
    by_cases hj0 : 0 < j.val
    · rw [dite_eq_left hj0]
      have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k < j),
          x ((cPerm k)⁻¹ j) = x ⟨j.val - 1, by omega⟩ := by
        intro k hk; rw [cPerm_inv_apply, dite_eq_left (Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun k : Fin (m + 1) => k < j)).card = j.val := by
        have hEq : Finset.univ.filter (fun k : Fin (m + 1) => k < j) = Finset.Iio j := by
          ext k; simp
        rw [hEq, Fin.card_Iio]
      rw [hcard]
    · rw [dite_eq_right hj0, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hlt : k < j := (Finset.mem_filter.mp hk).2
      omega
  have hB : x ((cPerm j)⁻¹ j) = x (Fin.last m) := by
    rw [cPerm_inv_apply, dite_eq_right (lt_irrefl j), dite_eq_left rfl]
  have hC : (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => j < k), x ((cPerm k)⁻¹ j)) =
      ((m - j.val : ℕ) : ℝ) * (if h : j.val < m then x ⟨j.val, by omega⟩ else 0) := by
    by_cases hjm : j.val < m
    · rw [dite_eq_left hjm]
      have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => j < k),
          x ((cPerm k)⁻¹ j) = x ⟨j.val, by omega⟩ := by
        intro k hk
        have hgt : j < k := (Finset.mem_filter.mp hk).2
        rw [cPerm_inv_apply, dite_eq_right (not_lt_of_gt hgt), dite_eq_right (ne_of_gt hgt)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun k : Fin (m + 1) => j < k)).card = m - j.val := by
        have hEq : Finset.univ.filter (fun k : Fin (m + 1) => j < k) = Finset.Ioi j := by
          ext k; simp
        rw [hEq, Fin.card_Ioi]
        omega
      rw [hcard]
    · rw [dite_eq_right hjm, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hgt : j < k := (Finset.mem_filter.mp hk).2
      omega
  rw [hA, hB, hC]

lemma tElem_L1Vec_eq_zero (m : ℕ) :
    evalRep (rhoStd (m + 1)) (tElem ℝ m) (L1Vec m) = 0 := by
  funext j
  rw [tElem_rhoStd_apply]
  have hsub : ((m - j.val : ℕ) : ℝ) = (m : ℝ) - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hL : L1Vec m (Fin.last m) = -(m : ℝ) := by simp [L1Vec]
  rw [hL, hsub]
  by_cases hj0 : 0 < j.val <;> by_cases hjm : j.val < m
  · have h1 : j.val - 1 < m := by omega
    simp only [dite_eq_left hj0, dite_eq_left hjm, L1Vec, ite_eq_left h1, ite_eq_left hjm, Pi.zero_apply]
    ring
  · have hjm' : j.val = m := by omega
    have h1 : j.val - 1 < m := by omega
    simp only [dite_eq_left hj0, dite_eq_right hjm, mul_zero, add_zero, L1Vec, ite_eq_left h1, Pi.zero_apply]
    rw [hjm']; ring
  · have hj0' : j.val = 0 := by omega
    simp only [dite_eq_right hj0, dite_eq_left hjm, mul_zero, zero_add, L1Vec, ite_eq_left hjm, Pi.zero_apply]
    rw [hj0']; simp
  · have hjm' : m = 0 := by omega
    have hj0' : j.val = 0 := by omega
    simp [hj0', hjm']

lemma tElem_embedV0_q1 (m : ℕ) :
    evalRep (rhoStd (m + 1)) (tElem ℝ m) (embedV0 (q1Vec m)) =
      ((m : ℝ) - 1) • q1Vec (m + 1) := by
  funext j
  rw [tElem_rhoStd_apply, embedV0_last, add_zero]
  simp only [Pi.smul_apply, smul_eq_mul, q1Vec, Nat.cast_add, Nat.cast_one]
  have hsub : ((m - j.val : ℕ) : ℝ) = (m : ℝ) - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  rw [hsub]
  by_cases hj0 : 0 < j.val <;> by_cases hjm : j.val < m
  · have h1 : j.val - 1 < m := by omega
    have hj1 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by rw [Nat.cast_sub hj0]; simp
    simp only [dite_eq_left hj0, dite_eq_left hjm, embedV0, dite_eq_left h1, q1Vec, hj1]
    ring
  · have hjm' : j.val = m := by omega
    have h1 : j.val - 1 < m := by omega
    have hj1 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by rw [Nat.cast_sub hj0]; simp
    simp only [dite_eq_left hj0, dite_eq_right hjm, mul_zero, add_zero, embedV0, dite_eq_left h1, q1Vec, hj1]
    rw [hjm']; ring
  · have hj0' : j.val = 0 := by omega
    simp only [dite_eq_right hj0, dite_eq_left hjm, mul_zero, zero_add, embedV0, q1Vec]
    rw [hj0']; simp; ring
  · have hm0 : m = 0 := by omega
    have hj0' : j.val = 0 := by omega
    simp [hm0, hj0']

lemma tElem_embedV0_q2 (m : ℕ) :
    evalRep (rhoStd (m + 1)) (tElem ℝ m) (embedV0 (q2Vec m)) =
      ((m : ℝ) - 2) • q2Vec (m + 1) := by
  funext j
  rw [tElem_rhoStd_apply, embedV0_last, add_zero]
  simp only [Pi.smul_apply, smul_eq_mul, q2Vec, Nat.cast_add, Nat.cast_one]
  have hsub : ((m - j.val : ℕ) : ℝ) = (m : ℝ) - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  rw [hsub]
  by_cases hj0 : 0 < j.val <;> by_cases hjm : j.val < m
  · have h1 : j.val - 1 < m := by omega
    have hj1 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by rw [Nat.cast_sub hj0]; simp
    simp only [dite_eq_left hj0, dite_eq_left hjm, embedV0, dite_eq_left h1, q2Vec, hj1]
    ring
  · have hjm' : j.val = m := by omega
    have h1 : j.val - 1 < m := by omega
    have hj1 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by rw [Nat.cast_sub hj0]; simp
    simp only [dite_eq_left hj0, dite_eq_right hjm, mul_zero, add_zero, embedV0, dite_eq_left h1, q2Vec, hj1]
    rw [hjm']; ring
  · have hj0' : j.val = 0 := by omega
    simp only [dite_eq_right hj0, dite_eq_left hjm, mul_zero, zero_add, embedV0, q2Vec]
    rw [hj0']; simp; ring
  · have hm0 : m = 0 := by omega
    have hj0' : j.val = 0 := by omega
    simp [hm0, hj0']

/-- Adjoint `t_m^*` maps `V_0(m + 1)` into `embedV0 (V_0(m))`. -/
lemma star_tElem_rhoStd_mem_embedV0 {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : isInV0 v) :
    ∃ y : Fin m → ℝ, isInV0 y ∧ evalRep (rhoStd (m + 1)) (starAlg (tElem ℝ m)) v = embedV0 y := by
  set z := evalRep (rhoStd (m + 1)) (starAlg (tElem ℝ m)) v
  have hzV0 : isInV0 z := by
    unfold z isInV0
    simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [← Finset.mul_sum, rhoStd_preserves_V0 w hv, mul_zero]
  have hzL1 : stdDot z (L1Vec m) = 0 := by
    rw [show z = evalRep (rhoStd (m + 1)) (starAlg (tElem ℝ m)) v from rfl,
      stdDot_comm, ← stdDot_evalRep_adj, tElem_L1Vec_eq_zero]
    simp [stdDot]
  have hzlast : z (Fin.last m) = 0 := by
    have hsum : ∑ i : Fin m, z i.castSucc + z (Fin.last m) = 0 := by
      simpa [isInV0, Fin.sum_univ_castSucc] using hzV0
    have hdot : ∑ i : Fin m, z i.castSucc - (m : ℝ) * z (Fin.last m) = 0 := by
      have h2 := hzL1
      unfold stdDot at h2
      rw [Fin.sum_univ_castSucc] at h2
      have hterm : ∀ i : Fin m, z i.castSucc * L1Vec m i.castSucc = z i.castSucc := by
        intro i; simp [L1Vec, i.isLt]
      have hlast : z (Fin.last m) * L1Vec m (Fin.last m) = -(m : ℝ) * z (Fin.last m) := by
        simp [L1Vec]; ring
      simp_rw [hterm, hlast] at h2
      linarith
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ((m : ℝ) + 1) * z (Fin.last m) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hm1
  refine ⟨fun i => z i.castSucc, ?_, ?_⟩
  · unfold isInV0
    have hsum : ∑ i : Fin m, z i.castSucc + z (Fin.last m) = 0 := by
      simpa [isInV0, Fin.sum_univ_castSucc] using hzV0
    linarith
  · funext i
    by_cases hi : i.val < m
    · have hi' : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hi', embedV0_castSucc]
    · have hi' : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hi', embedV0_last, hzlast]

lemma R_hook_V0_two_eq_zero (k : ℕ) (hk : 1 ≤ k) (v : Fin 2 → ℝ) (hv : isInV0 v) :
    evalRep (rhoStd 2) (R_hook ℝ 2 k) v = 0 := by
  by_cases hk2 : k ≤ 2
  · have hfac := hook_factor_tn ℝ 1 k hk hk2
    have hdot := congrArg (fun a => evalRep (rhoStd 2) a v) hfac
    rw [evalRep_smul, LinearMap.smul_apply, evalRep_mul, evalRep_mul,
      mul_apply_eq_comp, mul_apply_eq_comp] at hdot
    rcases star_tElem_rhoStd_mem_embedV0 (m := 1) hv with ⟨y, hyV0, hy⟩
    have hy0 : y = 0 := by
      funext i; have hsum : y 0 = 0 := by simpa [isInV0] using hyV0
      fin_cases i; exact hsum
    rw [hy, hy0] at hdot
    have he0 : embedV0 (0 : Fin 1 → ℝ) = 0 := by funext i; simp [embedV0]
    rw [he0, map_zero, map_zero] at hdot
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    exact (smul_eq_zero.mp hdot).resolve_left hk0
  · have h0 : R_hook ℝ 2 k = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hk2]; simp
    rw [h0, evalRep_zero]; rfl

lemma R_hook_V0_three_orth_q1_eq_zero (k : ℕ) (hk : 1 ≤ k) (v : Fin 3 → ℝ)
    (hv : isInV0 v) (hq1 : stdDot v (q1Vec 3) = 0) :
    evalRep (rhoStd 3) (R_hook ℝ 3 k) v = 0 := by
  by_cases hk3 : k ≤ 3
  · change evalRep (rhoStd (2 + 1)) (R_hook ℝ (2 + 1) k) v = 0
    have hfac := hook_factor_tn ℝ 2 k hk hk3
    have hact := congrArg (fun a => evalRep (rhoStd (2 + 1)) a v) hfac
    rw [evalRep_smul, LinearMap.smul_apply, evalRep_mul, evalRep_mul,
      mul_apply_eq_comp, mul_apply_eq_comp] at hact
    rcases star_tElem_rhoStd_mem_embedV0 (m := 2) hv with ⟨y, hyV0, hy⟩
    have hyq1 : stdDot y (q1Vec 2) = 0 := by
      calc stdDot y (q1Vec 2)
          = stdDot (embedV0 y) (embedV0 (q1Vec 2)) := (stdDot_embedV0 _ _).symm
        _ = stdDot (evalRep (rhoStd (2 + 1)) (starAlg (tElem ℝ 2)) v) (embedV0 (q1Vec 2)) := by rw [hy]
        _ = stdDot v (evalRep (rhoStd (2 + 1)) (tElem ℝ 2) (embedV0 (q1Vec 2))) := by
              rw [stdDot_comm, ← stdDot_evalRep_adj, stdDot_comm]
        _ = stdDot v ((((2 : ℕ) : ℝ) - 1) • q1Vec (2 + 1)) := by rw [tElem_embedV0_q1 2]
        _ = (((2 : ℕ) : ℝ) - 1) * stdDot v (q1Vec 3) := stdDot_smul_right _ _ _
        _ = 0 := by rw [hq1, mul_zero]
    have hy0 : y = 0 := by
      have hsum : y 0 + y 1 = 0 := by simpa [isInV0, Fin.sum_univ_two] using hyV0
      have hdot : y 0 * (-1) + y 1 * 1 = 0 := by
        have := hyq1; simp [stdDot, Fin.sum_univ_two, q1Vec] at this; linarith
      funext i; fin_cases i <;> dsimp <;> linarith
    rw [hy, hy0] at hact
    have he0 : embedV0 (0 : Fin 2 → ℝ) = 0 := by funext i; simp [embedV0]
    rw [he0, map_zero, map_zero] at hact
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    exact (smul_eq_zero.mp hact).resolve_left hk0
  · have h0 : R_hook ℝ 3 k = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hk3]; simp
    rw [h0, evalRep_zero]; rfl

lemma R_hook_V0_four_orth_q1_q2_eq_zero_gen (m : ℕ) (hm : m = 3) (k : ℕ) (hk : 1 ≤ k)
    (v : Fin (m + 1) → ℝ)
    (hv : isInV0 v) (hq1 : stdDot v (q1Vec (m + 1)) = 0) (hq2 : stdDot v (q2Vec (m + 1)) = 0) :
    evalRep (rhoStd (m + 1)) (R_hook ℝ (m + 1) k) v = 0 := by
  by_cases hk4 : k ≤ m + 1
  · have hfac := hook_factor_tn ℝ m k hk hk4
    have hact := congrArg (fun a => evalRep (rhoStd (m + 1)) a v) hfac
    rw [evalRep_smul, LinearMap.smul_apply, evalRep_mul, evalRep_mul,
      mul_apply_eq_comp, mul_apply_eq_comp] at hact
    rcases star_tElem_rhoStd_mem_embedV0 hv with ⟨y, hyV0, hy⟩
    have hyq1 : stdDot y (q1Vec m) = 0 := by
      calc stdDot y (q1Vec m)
          = stdDot (embedV0 y) (embedV0 (q1Vec m)) := (stdDot_embedV0 _ _).symm
        _ = stdDot (evalRep (rhoStd (m + 1)) (starAlg (tElem ℝ m)) v) (embedV0 (q1Vec m)) := by rw [hy]
        _ = stdDot v (evalRep (rhoStd (m + 1)) (tElem ℝ m) (embedV0 (q1Vec m))) := by
              rw [stdDot_comm, ← stdDot_evalRep_adj, stdDot_comm]
        _ = stdDot v (((m : ℝ) - 1) • q1Vec (m + 1)) := by rw [tElem_embedV0_q1 m]
        _ = ((m : ℝ) - 1) * stdDot v (q1Vec (m + 1)) := stdDot_smul_right _ _ _
        _ = 0 := by rw [hq1, mul_zero]
    have hyq2 : stdDot y (q2Vec m) = 0 := by
      calc stdDot y (q2Vec m)
          = stdDot (embedV0 y) (embedV0 (q2Vec m)) := (stdDot_embedV0 _ _).symm
        _ = stdDot (evalRep (rhoStd (m + 1)) (starAlg (tElem ℝ m)) v) (embedV0 (q2Vec m)) := by rw [hy]
        _ = stdDot v (evalRep (rhoStd (m + 1)) (tElem ℝ m) (embedV0 (q2Vec m))) := by
              rw [stdDot_comm, ← stdDot_evalRep_adj, stdDot_comm]
        _ = stdDot v (((m : ℝ) - 2) • q2Vec (m + 1)) := by rw [tElem_embedV0_q2 m]
        _ = ((m : ℝ) - 2) * stdDot v (q2Vec (m + 1)) := stdDot_smul_right _ _ _
        _ = 0 := by rw [hq2, mul_zero]
    have hy0_aux : ∀ (y3 : Fin 3 → ℝ), isInV0 y3 → stdDot y3 (q1Vec 3) = 0 → stdDot y3 (q2Vec 3) = 0 → y3 = 0 := by
      intro y3 hV0 h1 h2
      have hsum : y3 0 + y3 1 + y3 2 = 0 := by simpa [isInV0, Fin.sum_univ_three] using hV0
      have hd1 : y3 0 * (-2) + y3 1 * 0 + y3 2 * 2 = 0 := by
        have := h1; simp [stdDot, Fin.sum_univ_three, q1Vec] at this; linarith
      have hd2 : y3 0 * 4 + y3 1 * (-8) + y3 2 * 4 = 0 := by
        have := h2; simp [stdDot, Fin.sum_univ_three, q2Vec] at this; linarith
      funext i
      match i with
      | ⟨0, _⟩ => change y3 0 = 0; linarith
      | ⟨1, _⟩ => change y3 1 = 0; linarith
      | ⟨2, _⟩ => change y3 2 = 0; linarith
    have hy0 : y = 0 := by
      cases hm
      exact hy0_aux y hyV0 hyq1 hyq2
    rw [hy, hy0] at hact
    have he0 : embedV0 (0 : Fin m → ℝ) = 0 := by funext i; simp [embedV0]
    rw [he0, map_zero, map_zero] at hact
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    exact (smul_eq_zero.mp hact).resolve_left hk0
  · have h0 : R_hook ℝ (m + 1) k = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hk4]; simp
    rw [h0, evalRep_zero]; rfl

lemma R_hook_V0_four_orth_q1_q2_eq_zero (k : ℕ) (hk : 1 ≤ k) (v : Fin 4 → ℝ)
    (hv : isInV0 v) (hq1 : stdDot v (q1Vec 4) = 0) (hq2 : stdDot v (q2Vec 4) = 0) :
    evalRep (rhoStd 4) (R_hook ℝ 4 k) v = 0 := by
  have hgen : ∀ n : ℕ, n = 3 + 1 → ∀ (v : Fin n → ℝ),
      isInV0 v → stdDot v (q1Vec n) = 0 → stdDot v (q2Vec n) = 0 →
      evalRep (rhoStd n) (R_hook ℝ n k) v = 0 := by
    rintro _ rfl
    exact R_hook_V0_four_orth_q1_q2_eq_zero_gen 3 rfl k hk
  exact hgen 4 rfl v hv hq1 hq2

/-- `q1Vec n` is an eigenvector of `R_hook ℝ n k` for every `n ≥ 2` and `k`. -/
lemma R_hook_q1Vec_eig (n : ℕ) (hn : 2 ≤ n) :
    ∀ k : ℕ, ∃ c : ℝ, evalRep (rhoStd n) (R_hook ℝ n k) (q1Vec n) = c • q1Vec n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro k
    cases k with
    | zero => refine ⟨1, ?_⟩; rw [R_hook_zero, evalRep_rhoStd_one, one_smul]
    | succ j => refine ⟨0, ?_⟩; rw [zero_smul]; exact R_hook_V0_two_eq_zero (j + 1) (by omega) _ (q1Vec_mem_V0 2)
  | succ m hm ih =>
    intro k
    cases k with
    | zero => refine ⟨1, ?_⟩; rw [R_hook_zero, evalRep_rhoStd_one, one_smul]
    | succ j =>
      by_cases hkm : j + 1 ≤ m + 1
      · rcases ih (j + 1) with ⟨c1, hc1⟩
        rcases ih j with ⟨c0, hc0⟩
        have hint := hook_intertwine_tn ℝ m (j + 1) (by omega) hkm
        have hact := congrArg (fun a => evalRep (rhoStd (m + 1)) a (embedV0 (q1Vec m))) hint
        simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
          LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoStd_one, Nat.add_sub_cancel] at hact
        rw [tElem_embedV0_q1 m, map_smul, embedAlg_rhoStd_embedV0, embedAlg_rhoStd_embedV0,
          hc1, hc0] at hact
        have he1 : embedV0 (c1 • q1Vec m) = c1 • embedV0 (q1Vec m) := by
          funext i; by_cases h : i.val < m <;> simp [embedV0, h]
        have he0 : embedV0 (c0 • q1Vec m) = c0 • embedV0 (q1Vec m) := by
          funext i; by_cases h : i.val < m <;> simp [embedV0, h]
        rw [he1, he0, map_smul, jmElem_rhoStd_embedV0 (q1Vec_mem_V0 m)] at hact
        simp only [smul_smul, ← add_smul, map_smul, tElem_embedV0_q1 m] at hact
        have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm
        have hm1 : ((m : ℝ) - 1) ≠ 0 := by linarith
        refine ⟨c1 + (((m + 2 - (j + 1) : ℕ) : ℝ) + ((m : ℝ) - 1)) * c0, ?_⟩
        apply smul_right_injective _ hm1
        dsimp only
        rw [hact, smul_smul]
        congr 1; ring
      · refine ⟨0, ?_⟩
        have h0 : R_hook ℝ (m + 1) (j + 1) = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hkm]; simp
        rw [h0, evalRep_zero, zero_smul]; rfl

/-- `q2Vec n` is an eigenvector of `R_hook ℝ n k` for every `n ≥ 3` and `k`. -/
lemma R_hook_q2Vec_eig (n : ℕ) (hn : 3 ≤ n) :
    ∀ k : ℕ, ∃ c : ℝ, evalRep (rhoStd n) (R_hook ℝ n k) (q2Vec n) = c • q2Vec n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro k
    cases k with
    | zero => refine ⟨1, ?_⟩; rw [R_hook_zero, evalRep_rhoStd_one, one_smul]
    | succ j =>
      refine ⟨0, ?_⟩; rw [zero_smul]
      apply R_hook_V0_three_orth_q1_eq_zero (j + 1) (by omega) _ (q2Vec_mem_V0 3)
      simp [stdDot, Fin.sum_univ_three, q1Vec, q2Vec]; norm_num
  | succ m hm ih =>
    intro k
    cases k with
    | zero => refine ⟨1, ?_⟩; rw [R_hook_zero, evalRep_rhoStd_one, one_smul]
    | succ j =>
      by_cases hkm : j + 1 ≤ m + 1
      · rcases ih (j + 1) with ⟨c1, hc1⟩
        rcases ih j with ⟨c0, hc0⟩
        have hint := hook_intertwine_tn ℝ m (j + 1) (by omega) hkm
        have hact := congrArg (fun a => evalRep (rhoStd (m + 1)) a (embedV0 (q2Vec m))) hint
        simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
          LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoStd_one, Nat.add_sub_cancel] at hact
        rw [tElem_embedV0_q2 m, map_smul, embedAlg_rhoStd_embedV0, embedAlg_rhoStd_embedV0,
          hc1, hc0] at hact
        have he1 : embedV0 (c1 • q2Vec m) = c1 • embedV0 (q2Vec m) := by
          funext i; by_cases h : i.val < m <;> simp [embedV0, h]
        have he0 : embedV0 (c0 • q2Vec m) = c0 • embedV0 (q2Vec m) := by
          funext i; by_cases h : i.val < m <;> simp [embedV0, h]
        rw [he1, he0, map_smul, jmElem_rhoStd_embedV0 (q2Vec_mem_V0 m)] at hact
        simp only [smul_smul, ← add_smul, map_smul, tElem_embedV0_q2 m] at hact
        have hm3R : (3 : ℝ) ≤ m := by exact_mod_cast hm
        have hm2 : ((m : ℝ) - 2) ≠ 0 := by linarith
        refine ⟨c1 + (((m + 2 - (j + 1) : ℕ) : ℝ) + ((m : ℝ) - 1)) * c0, ?_⟩
        apply smul_right_injective _ hm2
        dsimp only
        rw [hact, smul_smul]
        congr 1; ring
      · refine ⟨0, ?_⟩
        have h0 : R_hook ℝ (m + 1) (j + 1) = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hkm]; simp
        rw [h0, evalRep_zero, zero_smul]; rfl

/-- Adjoint of `hook_intertwine_tn`: `t_m^* * R_{m+1, k} = (ι(R_{m, k}) + ι(R_{m, k-1}) * ((m+2-k) + J_{m+1})) * t_m^*`. -/
lemma hook_intertwine_tn_star (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    starAlg (tElem ℝ m) * R_hook ℝ (m + 1) k =
      (embedAlg ℝ (R_hook ℝ m k) +
        (((m + 2 - k : ℕ) : ℝ) • (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin (m + 1)))) + jmElem ℝ m) *
          embedAlg ℝ (R_hook ℝ m (k - 1))) * starAlg (tElem ℝ m) := by
  have h := congrArg starAlg (hook_intertwine_tn ℝ m k hk1 hkm)
  rw [starAlg_mul, starAlg_R_hook, starAlg_mul, starAlg_add, starAlg_embedAlg, starAlg_R_hook,
    starAlg_mul, starAlg_embedAlg, starAlg_R_hook, starAlg_add, starAlg_smul, starAlg_one,
    starAlg_jmElem] at h
  have hcomm : embedAlg ℝ (R_hook ℝ m (k - 1)) *
      (((m + 2 - k : ℕ) : ℝ) • (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin (m + 1)))) + jmElem ℝ m) =
      (((m + 2 - k : ℕ) : ℝ) • (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin (m + 1)))) + jmElem ℝ m) *
        embedAlg ℝ (R_hook ℝ m (k - 1)) := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, jmElem_comm_embedAlg]
  rw [hcomm] at h
  exact h

/-- On `V_0(n) ∩ {q1}⊥` (`n ≥ 3`), every Rayleigh quotient of `R_hook ℝ n k` is `≤ E2Seq n k`. -/
theorem V0_orth_q1_rayleigh_le (n : ℕ) (hn : 3 ≤ n) :
    ∀ k ≤ n, ∀ v : Fin n → ℝ, isInV0 v → stdDot v (q1Vec n) = 0 →
      stdDot v (evalRep (rhoStd n) (R_hook ℝ n k) v) ≤ (E2Seq n k : ℝ) * stdDot v v := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro k _ v hv hq1
    cases k with
    | zero => rw [R_hook_zero, evalRep_rhoStd_one]; simp [E2Seq]
    | succ j =>
      rw [R_hook_V0_three_orth_q1_eq_zero (j + 1) (by omega) v hv hq1]
      simp [stdDot, E2Seq]
  | succ m hm ih =>
    intro k hk
    let S : Submodule ℝ (Fin (m + 1) → ℝ) :=
      { carrier := { v | isInV0 v ∧ stdDot v (q1Vec (m + 1)) = 0 }
        add_mem' := fun {a b} ha hb => ⟨by
            unfold isInV0; simp_rw [Pi.add_apply]; rw [Finset.sum_add_distrib, ha.1, hb.1, add_zero],
          by rw [stdDot_add_left, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨by simp [isInV0], by simp [stdDot]⟩
        smul_mem' := fun c {a} ha => ⟨by
            unfold isInV0; simp_rw [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, ha.1, mul_zero],
          by rw [stdDot_smul_left, ha.2, mul_zero]⟩ }
    have hT_pres : ∀ v ∈ S, evalRep (rhoStd (m + 1)) (R_hook ℝ (m + 1) k) v ∈ S := by
      intro v hv
      refine ⟨?_, ?_⟩
      · unfold isInV0
        simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [← Finset.mul_sum, rhoStd_preserves_V0 w hv.1, mul_zero]
      · rcases R_hook_q1Vec_eig (m + 1) (by omega) k with ⟨c, hc⟩
        rw [stdDot_evalRep_adj, starAlg_R_hook, hc, stdDot_smul_right, hv.2, mul_zero]
    have hsym : ∀ x y : Fin (m + 1) → ℝ,
        (∑ i, evalRep (rhoStd (m + 1)) (R_hook ℝ (m + 1) k) x i * y i) =
          ∑ i, x i * evalRep (rhoStd (m + 1)) (R_hook ℝ (m + 1) k) y i := fun x y => by
      simpa [stdDot, starAlg_R_hook] using stdDot_evalRep_adj (R_hook ℝ (m + 1) k) x y
    intro v hv hq1
    exact rayleigh_le_of_eig_le S (evalRep (rhoStd (m + 1)) (R_hook ℝ (m + 1) k)) hT_pres hsym
      (E2Seq (m + 1) k : ℝ) (by
        intro μ u hu hu0 heig
        cases k with
        | zero =>
          rw [R_hook_zero, evalRep_rhoStd_one] at heig
          have h1 : (1 : ℝ) • u = μ • u := by simpa using heig
          have hμ : μ = 1 := (smul_left_injective ℝ hu0 h1).symm
          rw [hμ]; simp [E2Seq]
        | succ j =>
          by_cases hμ0 : μ ≤ 0
          · exact le_trans hμ0 (Nat.cast_nonneg _)
          · push Not at hμ0
            rcases star_tElem_rhoStd_mem_embedV0 hu.1 with ⟨y, hyV0, hy⟩
            have hyne : y ≠ 0 := by
              intro hy0
              have hfac := congrArg (fun a => evalRep (rhoStd (m + 1)) a u)
                (hook_factor_tn ℝ m (j + 1) (by omega) hk)
              rw [evalRep_smul, LinearMap.smul_apply, heig, smul_smul, evalRep_mul, evalRep_mul,
                mul_apply_eq_comp, mul_apply_eq_comp, hy, hy0] at hfac
              have he0 : embedV0 (0 : Fin m → ℝ) = 0 := by funext i; simp [embedV0]
              rw [he0, map_zero, map_zero] at hfac
              have hpos : ((j + 1 : ℕ) : ℝ) * μ ≠ 0 := by positivity
              exact hu0 ((smul_eq_zero.mp hfac).resolve_left hpos)
            have hyq1 : stdDot y (q1Vec m) = 0 := by
              calc stdDot y (q1Vec m)
                  = stdDot (embedV0 y) (embedV0 (q1Vec m)) := (stdDot_embedV0 _ _).symm
                _ = stdDot (evalRep (rhoStd (m + 1)) (starAlg (tElem ℝ m)) u) (embedV0 (q1Vec m)) := by rw [hy]
                _ = stdDot u (evalRep (rhoStd (m + 1)) (tElem ℝ m) (embedV0 (q1Vec m))) := by
                      rw [stdDot_comm, ← stdDot_evalRep_adj, stdDot_comm]
                _ = ((m : ℝ) - 1) * stdDot u (q1Vec (m + 1)) := by
                      rw [tElem_embedV0_q1 m, stdDot_smul_right]
                _ = 0 := by rw [hu.2, mul_zero]
            have hint := congrArg (fun a => evalRep (rhoStd (m + 1)) a u)
              (hook_intertwine_tn_star m (j + 1) (by omega) hk)
            simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
              LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoStd_one, Nat.add_sub_cancel] at hint
            rw [heig, map_smul, hy, embedAlg_rhoStd_embedV0, embedAlg_rhoStd_embedV0] at hint
            have hR0V0 : isInV0 (evalRep (rhoStd m) (R_hook ℝ m j) y) := by
              unfold isInV0
              simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun w _ => ?_
              rw [← Finset.mul_sum, rhoStd_preserves_V0 w hyV0, mul_zero]
            rw [jmElem_rhoStd_embedV0 hR0V0] at hint
            have hdot := congrArg (fun z => stdDot (embedV0 y) z) hint
            rw [stdDot_smul_right, stdDot_add_right, stdDot_add_right, stdDot_smul_right,
              stdDot_smul_right, stdDot_embedV0, stdDot_embedV0, stdDot_embedV0] at hdot
            have hcoeff : ((m + 2 - (j + 1) : ℕ) : ℝ) + ((m : ℝ) - 1) =
                ((2 * (m : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hcoeff_nn : (0 : ℝ) ≤ ((2 * (m : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
              have : (0 : ℤ) ≤ 2 * (m : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) := by omega
              exact_mod_cast this
            have hle1 : stdDot y (evalRep (rhoStd m) (R_hook ℝ m (j + 1)) y) ≤
                (E2Seq m (j + 1) : ℝ) * stdDot y y := by
              by_cases hj : j + 1 ≤ m
              · exact ih (j + 1) hj y hyV0 hyq1
              · have h0 : R_hook ℝ m (j + 1) = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hj]; simp
                rw [h0, evalRep_zero]
                simp [stdDot]
                exact mul_nonneg (Nat.cast_nonneg _) (stdDot_self_nonneg y)
            have hle0 : stdDot y (evalRep (rhoStd m) (R_hook ℝ m j) y) ≤
                (E2Seq m j : ℝ) * stdDot y y := ih j (by omega) y hyV0 hyq1
            have hypos : 0 < stdDot y y :=
              lt_of_le_of_ne (stdDot_self_nonneg y) (Ne.symm (mt (stdDot_self_eq_zero_iff y).mp hyne))
            have hrec := E2Seq_rec m (j + 1) hm (by omega) hk
            simp only [Nat.add_sub_cancel] at hrec
            have hmul : μ * stdDot y y ≤ (E2Seq (m + 1) (j + 1) : ℝ) * stdDot y y := by
              have hdot' : μ * stdDot y y =
                  stdDot y (evalRep (rhoStd m) (R_hook ℝ m (j + 1)) y) +
                  ((2 * (m : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
                    stdDot y (evalRep (rhoStd m) (R_hook ℝ m j) y) := by
                rw [hdot, ← hcoeff]; ring
              rw [hdot', hrec]
              have h0' := mul_le_mul_of_nonneg_left hle0 hcoeff_nn
              linarith
            exact le_of_mul_le_mul_right hmul hypos) v ⟨hv, hq1⟩

/-- On `V_0(n) ∩ {q1, q2}⊥` (`n ≥ 4`), every Rayleigh quotient of `R_hook ℝ n k` is `≤ E3Seq n k`. -/
theorem V0_orth_q1_q2_rayleigh_le (n : ℕ) (hn : 4 ≤ n) :
    ∀ k ≤ n, ∀ v : Fin n → ℝ, isInV0 v → stdDot v (q1Vec n) = 0 → stdDot v (q2Vec n) = 0 →
      stdDot v (evalRep (rhoStd n) (R_hook ℝ n k) v) ≤ (E3Seq n k : ℝ) * stdDot v v := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro k _ v hv hq1 hq2
    cases k with
    | zero => rw [R_hook_zero, evalRep_rhoStd_one]; simp [E3Seq]
    | succ j =>
      rw [R_hook_V0_four_orth_q1_q2_eq_zero (j + 1) (by omega) v hv hq1 hq2]
      simp [stdDot, E3Seq]
  | succ m hm ih =>
    intro k hk
    let S : Submodule ℝ (Fin (m + 1) → ℝ) :=
      { carrier := { v | isInV0 v ∧ stdDot v (q1Vec (m + 1)) = 0 ∧ stdDot v (q2Vec (m + 1)) = 0 }
        add_mem' := fun {a b} ha hb => ⟨by
            unfold isInV0; simp_rw [Pi.add_apply]; rw [Finset.sum_add_distrib, ha.1, hb.1, add_zero],
          by rw [stdDot_add_left, ha.2.1, hb.2.1, add_zero],
          by rw [stdDot_add_left, ha.2.2, hb.2.2, add_zero]⟩
        zero_mem' := ⟨by simp [isInV0], by simp [stdDot], by simp [stdDot]⟩
        smul_mem' := fun c {a} ha => ⟨by
            unfold isInV0; simp_rw [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, ha.1, mul_zero],
          by rw [stdDot_smul_left, ha.2.1, mul_zero],
          by rw [stdDot_smul_left, ha.2.2, mul_zero]⟩ }
    have hT_pres : ∀ v ∈ S, evalRep (rhoStd (m + 1)) (R_hook ℝ (m + 1) k) v ∈ S := by
      intro v hv
      refine ⟨?_, ?_, ?_⟩
      · unfold isInV0
        simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [← Finset.mul_sum, rhoStd_preserves_V0 w hv.1, mul_zero]
      · rcases R_hook_q1Vec_eig (m + 1) (by omega) k with ⟨c, hc⟩
        rw [stdDot_evalRep_adj, starAlg_R_hook, hc, stdDot_smul_right, hv.2.1, mul_zero]
      · rcases R_hook_q2Vec_eig (m + 1) (by omega) k with ⟨c, hc⟩
        rw [stdDot_evalRep_adj, starAlg_R_hook, hc, stdDot_smul_right, hv.2.2, mul_zero]
    have hsym : ∀ x y : Fin (m + 1) → ℝ,
        (∑ i, evalRep (rhoStd (m + 1)) (R_hook ℝ (m + 1) k) x i * y i) =
          ∑ i, x i * evalRep (rhoStd (m + 1)) (R_hook ℝ (m + 1) k) y i := fun x y => by
      simpa [stdDot, starAlg_R_hook] using stdDot_evalRep_adj (R_hook ℝ (m + 1) k) x y
    intro v hv hq1 hq2
    exact rayleigh_le_of_eig_le S (evalRep (rhoStd (m + 1)) (R_hook ℝ (m + 1) k)) hT_pres hsym
      (E3Seq (m + 1) k : ℝ) (by
        intro μ u hu hu0 heig
        cases k with
        | zero =>
          rw [R_hook_zero, evalRep_rhoStd_one] at heig
          have h1 : (1 : ℝ) • u = μ • u := by simpa using heig
          have hμ : μ = 1 := (smul_left_injective ℝ hu0 h1).symm
          rw [hμ]; simp [E3Seq]
        | succ j =>
          by_cases hμ0 : μ ≤ 0
          · exact le_trans hμ0 (Nat.cast_nonneg _)
          · push Not at hμ0
            rcases star_tElem_rhoStd_mem_embedV0 hu.1 with ⟨y, hyV0, hy⟩
            have hyne : y ≠ 0 := by
              intro hy0
              have hfac := congrArg (fun a => evalRep (rhoStd (m + 1)) a u)
                (hook_factor_tn ℝ m (j + 1) (by omega) hk)
              rw [evalRep_smul, LinearMap.smul_apply, heig, smul_smul, evalRep_mul, evalRep_mul,
                mul_apply_eq_comp, mul_apply_eq_comp, hy, hy0] at hfac
              have he0 : embedV0 (0 : Fin m → ℝ) = 0 := by funext i; simp [embedV0]
              rw [he0, map_zero, map_zero] at hfac
              have hpos : ((j + 1 : ℕ) : ℝ) * μ ≠ 0 := by positivity
              exact hu0 ((smul_eq_zero.mp hfac).resolve_left hpos)
            have hyq1 : stdDot y (q1Vec m) = 0 := by
              calc stdDot y (q1Vec m)
                  = stdDot (embedV0 y) (embedV0 (q1Vec m)) := (stdDot_embedV0 _ _).symm
                _ = stdDot (evalRep (rhoStd (m + 1)) (starAlg (tElem ℝ m)) u) (embedV0 (q1Vec m)) := by rw [hy]
                _ = stdDot u (evalRep (rhoStd (m + 1)) (tElem ℝ m) (embedV0 (q1Vec m))) := by
                      rw [stdDot_comm, ← stdDot_evalRep_adj, stdDot_comm]
                _ = ((m : ℝ) - 1) * stdDot u (q1Vec (m + 1)) := by
                      rw [tElem_embedV0_q1 m, stdDot_smul_right]
                _ = 0 := by rw [hu.2.1, mul_zero]
            have hyq2 : stdDot y (q2Vec m) = 0 := by
              calc stdDot y (q2Vec m)
                  = stdDot (embedV0 y) (embedV0 (q2Vec m)) := (stdDot_embedV0 _ _).symm
                _ = stdDot (evalRep (rhoStd (m + 1)) (starAlg (tElem ℝ m)) u) (embedV0 (q2Vec m)) := by rw [hy]
                _ = stdDot u (evalRep (rhoStd (m + 1)) (tElem ℝ m) (embedV0 (q2Vec m))) := by
                      rw [stdDot_comm, ← stdDot_evalRep_adj, stdDot_comm]
                _ = ((m : ℝ) - 2) * stdDot u (q2Vec (m + 1)) := by
                      rw [tElem_embedV0_q2 m, stdDot_smul_right]
                _ = 0 := by rw [hu.2.2, mul_zero]
            have hint := congrArg (fun a => evalRep (rhoStd (m + 1)) a u)
              (hook_intertwine_tn_star m (j + 1) (by omega) hk)
            simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
              LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoStd_one, Nat.add_sub_cancel] at hint
            rw [heig, map_smul, hy, embedAlg_rhoStd_embedV0, embedAlg_rhoStd_embedV0] at hint
            have hR0V0 : isInV0 (evalRep (rhoStd m) (R_hook ℝ m j) y) := by
              unfold isInV0
              simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun w _ => ?_
              rw [← Finset.mul_sum, rhoStd_preserves_V0 w hyV0, mul_zero]
            rw [jmElem_rhoStd_embedV0 hR0V0] at hint
            have hdot := congrArg (fun z => stdDot (embedV0 y) z) hint
            rw [stdDot_smul_right, stdDot_add_right, stdDot_add_right, stdDot_smul_right,
              stdDot_smul_right, stdDot_embedV0, stdDot_embedV0, stdDot_embedV0] at hdot
            have hcoeff : ((m + 2 - (j + 1) : ℕ) : ℝ) + ((m : ℝ) - 1) =
                ((2 * (m : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hcoeff_nn : (0 : ℝ) ≤ ((2 * (m : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
              have : (0 : ℤ) ≤ 2 * (m : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) := by omega
              exact_mod_cast this
            have hle1 : stdDot y (evalRep (rhoStd m) (R_hook ℝ m (j + 1)) y) ≤
                (E3Seq m (j + 1) : ℝ) * stdDot y y := by
              by_cases hj : j + 1 ≤ m
              · exact ih (j + 1) hj y hyV0 hyq1 hyq2
              · have h0 : R_hook ℝ m (j + 1) = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hj]; simp
                rw [h0, evalRep_zero]
                simp [stdDot]
                exact mul_nonneg (Nat.cast_nonneg _) (stdDot_self_nonneg y)
            have hle0 : stdDot y (evalRep (rhoStd m) (R_hook ℝ m j) y) ≤
                (E3Seq m j : ℝ) * stdDot y y := ih j (by omega) y hyV0 hyq1 hyq2
            have hypos : 0 < stdDot y y :=
              lt_of_le_of_ne (stdDot_self_nonneg y) (Ne.symm (mt (stdDot_self_eq_zero_iff y).mp hyne))
            have hrec := E3Seq_rec m (j + 1) hm (by omega) hk
            simp only [Nat.add_sub_cancel] at hrec
            have hmul : μ * stdDot y y ≤ (E3Seq (m + 1) (j + 1) : ℝ) * stdDot y y := by
              have hdot' : μ * stdDot y y =
                  stdDot y (evalRep (rhoStd m) (R_hook ℝ m (j + 1)) y) +
                  ((2 * (m : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
                    stdDot y (evalRep (rhoStd m) (R_hook ℝ m j) y) := by
                rw [hdot, ← hcoeff]; ring
              rw [hdot', hrec]
              have h0' := mul_le_mul_of_nonneg_left hle0 hcoeff_nn
              linarith
            exact le_of_mul_le_mul_right hmul hypos) v ⟨hv, hq1, hq2⟩

/-! ### Pair-Space Branching Decompositions for `U` and `W` -/

/-- Explicit closed form for `wVec n (i, j)` (`n ≥ 3`). -/
lemma wVec_apply {n : ℕ} (hn : 3 ≤ n) (p : PairIdx n) :
    wVec n p =
      ((p.1.2.val : ℝ) - (p.1.1.val : ℝ)) -
      (((p.1.1.val : ℝ) ^ 2 - ((n : ℝ) - 1) * (p.1.1.val : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2) +
       ((p.1.2.val : ℝ) ^ 2 - ((n : ℝ) - 1) * (p.1.2.val : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2)) /
        ((n : ℝ) - 2) +
      (n : ℝ) * ((n : ℝ) + 1) / (3 * ((n : ℝ) - 2)) := by
  have hsum_id : ∀ m : ℕ, ∑ i : Fin m, (i.val : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Fin.sum_univ_castSucc, Fin.val_last]; simp_rw [Fin.val_castSucc]; rw [ih]; push_cast; ring
  have hvs : ∀ i : Fin n, vertexSum 1 (dVec n) i =
      (i.val : ℝ) ^ 2 - ((n : ℝ) - 1) * (i.val : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro i
    unfold vertexSum
    have hsplit : (∑ j : Fin n, pairExt 1 (dVec n) i j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), ((i.val : ℝ) - (j.val : ℝ))) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((j.val : ℝ) - (i.val : ℝ))) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hlt | heq | hgt
      · simp [pairExt_lt 1 (dVec n) hlt, dVec, hlt, not_lt_of_gt hlt]
      · simp [heq, pairExt_self]
      · simp [pairExt_gt 1 (dVec n) hgt, dVec, hgt, not_lt_of_gt hgt]
    rw [hsplit]
    have hA : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), ((i.val : ℝ) - (j.val : ℝ)) =
        (i.val : ℝ) * ((i.val : ℝ) + 1) / 2 := by
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), ((i.val : ℝ) - (j.val : ℝ)) =
          ∑ k : Fin i.val, ((i.val : ℝ) - (k.val : ℝ)) := by
        refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro k _; exact ⟨⟨k.val, lt_trans k.isLt i.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
        · intro _ _; rfl
      rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum_id]
      ring
    have hB : ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((j.val : ℝ) - (i.val : ℝ)) =
        ((n : ℝ) - 1 - (i.val : ℝ)) * ((n : ℝ) - (i.val : ℝ)) / 2 := by
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((j.val : ℝ) - (i.val : ℝ)) =
          ∑ k : Fin (n - 1 - i.val), ((k.val : ℝ) + 1) := by
        refine Finset.sum_bij (fun j hj => ⟨j.val - i.val - 1, by
            have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hval := Fin.mk.inj h
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨i.val + 1 + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            show i.val < i.val + 1 + k.val; omega⟩, ?_⟩
          ext; dsimp; omega
        · intro j hj
          have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
          have hsub : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
            have : i.val + 1 ≤ j.val := by omega
            have h1 : j.val - i.val - 1 = j.val - (i.val + 1) := by omega
            rw [h1, Nat.cast_sub this]; push_cast; ring
          simp only [hsub]; ring
      rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_id]
      have hcast : ((n - 1 - i.val : ℕ) : ℝ) = (n : ℝ) - 1 - (i.val : ℝ) := by
        have h1 : 1 + i.val ≤ n := by omega
        have h2 : n - 1 - i.val = n - (1 + i.val) := by omega
        rw [h2, Nat.cast_sub h1]; push_cast; ring
      rw [hcast]; ring
    rw [hA, hB]; ring
  have htot : ∑ q : PairIdx n, dVec n q = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) / 6 := by
    have hsum2 : ∀ m : ℕ, ∑ i : Fin m, (i.val : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
      intro m; induction m with
      | zero => simp
      | succ k ih => rw [Fin.sum_univ_castSucc, Fin.val_last]; simp_rw [Fin.val_castSucc]; rw [ih]; push_cast; ring
    have h2 := sum_vertexSum_plus (dVec n)
    simp_rw [hvs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_id, hsum2] at h2
    linarith
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  simp only [wVec, projU, LinearMap.coe_mk, AddHom.coe_mk, hvs, htot]
  dsimp only [dVec]
  field_simp
  ring

/-- Universal 5-term coordinate formula for `t_m v` on `PairVec (m + 1)`. -/
lemma tElem_rhoPair_apply {m : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (v : PairVec (m + 1)) (p : PairIdx (m + 1)) :
    evalRep (rhoPair (m + 1) eps heps) (tElem ℝ m) v p =
      (p.1.1.val : ℝ) * (if h : 0 < p.1.1.val then
          v ⟨(⟨p.1.1.val - 1, by omega⟩, ⟨p.1.2.val - 1, by omega⟩), by
            show p.1.1.val - 1 < p.1.2.val - 1; have := p.2; omega⟩ else 0) +
      eps * v ⟨(⟨p.1.2.val - 1, by have := p.2; omega⟩, Fin.last m), by
        show p.1.2.val - 1 < m; have := p.2; omega⟩ +
      ((p.1.2.val - p.1.1.val - 1 : ℕ) : ℝ) * (if h : p.1.1.val + 1 < p.1.2.val then
          v ⟨(⟨p.1.1.val, by have := p.2; omega⟩, ⟨p.1.2.val - 1, by omega⟩), by
            show p.1.1.val < p.1.2.val - 1; omega⟩ else 0) +
      v ⟨(⟨p.1.1.val, by have := p.2; omega⟩, Fin.last m), by
        show p.1.1.val < m; have := p.2; omega⟩ +
      ((m - p.1.2.val : ℕ) : ℝ) * (if h : p.1.2.val < m then
          v ⟨(⟨p.1.1.val, by have := p.2; omega⟩, ⟨p.1.2.val, by omega⟩), p.2⟩ else 0) := by
  unfold tElem
  rw [evalRep_sum]
  simp_rw [evalRep_single, one_smul]
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  change ∑ k : Fin (m + 1), pairExt eps v ((cPerm k)⁻¹ p.1.1) ((cPerm k)⁻¹ p.1.2) = _
  set i := p.1.1
  set j := p.1.2
  have hij : i < j := p.2
  let F : Fin (m + 1) → ℝ := fun k => pairExt eps v ((cPerm k)⁻¹ i) ((cPerm k)⁻¹ j)
  -- Partition Fin (m + 1) into k < i, k = i, i < k < j, k = j, j < k
  have hpart : ∑ k : Fin (m + 1), F k =
      (∑ k ∈ Finset.univ.filter (fun k => k < i), F k) +
      F i +
      (∑ k ∈ Finset.univ.filter (fun k => i < k ∧ k < j), F k) +
      F j +
      (∑ k ∈ Finset.univ.filter (fun k => j < k), F k) := by
    have hterm : ∀ k : Fin (m + 1), F k =
        (if k < i then F k else 0) + (if k = i then F k else 0) +
        (if i < k ∧ k < j then F k else 0) + (if k = j then F k else 0) +
        (if j < k then F k else 0) := by
      intro k
      rcases lt_trichotomy k i with h1 | rfl | h1
      · have h2 : k < j := lt_trans h1 hij
        simp [h1, ne_of_lt h1, not_lt_of_gt h1, ne_of_lt h2, not_lt_of_gt h2]
      · simp [hij, ne_of_lt hij, not_lt_of_gt hij]
      · rcases lt_trichotomy k j with h2 | rfl | h2
        · simp [h1, h2, not_lt_of_gt h1, ne_of_gt h1, ne_of_lt h2, not_lt_of_gt h2]
        · simp [hij, not_lt_of_gt hij, ne_of_gt hij]
        · simp [h1, h2, not_lt_of_gt h1, ne_of_gt h1, not_lt_of_gt h2, ne_of_gt h2]
    conv_lhs => arg 2; ext k; rw [hterm k]
    simp only [Finset.sum_add_distrib]
    have hi_sum : ∑ k : Fin (m + 1), (if k = i then F k else 0) = F i := by simp
    have hj_sum : ∑ k : Fin (m + 1), (if k = j then F k else 0) = F j := by simp
    rw [hi_sum, hj_sum, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [hpart]
  -- Evaluate each of the 5 pieces!
  have h1 : (∑ k ∈ Finset.univ.filter (fun k => k < i), F k) =
      (i.val : ℝ) * (if h : 0 < i.val then
        v ⟨(⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩), by show i.val - 1 < j.val - 1; omega⟩ else 0) := by
    by_cases hi0 : 0 < i.val
    · rw [dite_eq_left hi0]
      have hconst : ∀ k ∈ Finset.univ.filter (fun k => k < i), F k =
          v ⟨(⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩), by show i.val - 1 < j.val - 1; omega⟩ := by
        intro k hk
        have hki : k < i := (Finset.mem_filter.mp hk).2
        have hkj : k < j := lt_trans hki hij
        simp only [F, cPerm_inv_apply, dite_eq_left hki, dite_eq_left hkj]
        exact pairExt_lt eps v (show (⟨i.val - 1, by omega⟩ : Fin (m + 1)) < ⟨j.val - 1, by omega⟩ by
          show i.val - 1 < j.val - 1; omega)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun k : Fin (m + 1) => k < i)).card = i.val := by
        have hEq : Finset.univ.filter (fun k : Fin (m + 1) => k < i) = Finset.Iio i := by ext k; simp
        rw [hEq, Fin.card_Iio]
      rw [hcard]
    · rw [dite_eq_right hi0, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hki : k < i := (Finset.mem_filter.mp hk).2
      omega
  have h2 : F i = eps * v ⟨(⟨j.val - 1, by omega⟩, Fin.last m), by show j.val - 1 < m; omega⟩ := by
    simp only [F, cPerm_inv_apply, dite_eq_right (lt_irrefl i), dite_eq_left hij]
    exact pairExt_gt eps v (show (⟨j.val - 1, by omega⟩ : Fin (m + 1)) < Fin.last m by
      show j.val - 1 < m; omega)
  have h3 : (∑ k ∈ Finset.univ.filter (fun k => i < k ∧ k < j), F k) =
      ((j.val - i.val - 1 : ℕ) : ℝ) * (if h : i.val + 1 < j.val then
        v ⟨(⟨i.val, by omega⟩, ⟨j.val - 1, by omega⟩), by show i.val < j.val - 1; omega⟩ else 0) := by
    by_cases hgap : i.val + 1 < j.val
    · rw [dite_eq_left hgap]
      have hconst : ∀ k ∈ Finset.univ.filter (fun k => i < k ∧ k < j), F k =
          v ⟨(⟨i.val, by omega⟩, ⟨j.val - 1, by omega⟩), by show i.val < j.val - 1; omega⟩ := by
        intro k hk
        have ⟨hik, hkj⟩ := (Finset.mem_filter.mp hk).2
        simp only [F, cPerm_inv_apply, dite_eq_right (not_lt_of_gt hik), dite_eq_right (ne_of_gt hik), dite_eq_left hkj]
        exact pairExt_lt eps v (show (⟨i.val, by omega⟩ : Fin (m + 1)) < ⟨j.val - 1, by omega⟩ by
          show i.val < j.val - 1; omega)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun k : Fin (m + 1) => i < k ∧ k < j)).card = j.val - i.val - 1 := by
        have hEq : Finset.univ.filter (fun k : Fin (m + 1) => i < k ∧ k < j) = Finset.Ioo i j := by
          ext k; simp
        rw [hEq, Fin.card_Ioo]
      rw [hcard]
    · rw [dite_eq_right hgap, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have ⟨hik, hkj⟩ := (Finset.mem_filter.mp hk).2
      have : i.val < k.val := hik
      have : k.val < j.val := hkj
      omega
  have h4 : F j = v ⟨(⟨i.val, by omega⟩, Fin.last m), by show i.val < m; omega⟩ := by
    simp only [F, cPerm_inv_apply, dite_eq_right (not_lt_of_gt hij), dite_eq_right (ne_of_gt hij),
      dite_eq_right (lt_irrefl j)]
    exact pairExt_lt eps v (show (⟨i.val, by omega⟩ : Fin (m + 1)) < Fin.last m by show i.val < m; omega)
  have h5 : (∑ k ∈ Finset.univ.filter (fun k => j < k), F k) =
      ((m - j.val : ℕ) : ℝ) * (if h : j.val < m then
        v ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), hij⟩ else 0) := by
    by_cases hjm : j.val < m
    · rw [dite_eq_left hjm]
      have hconst : ∀ k ∈ Finset.univ.filter (fun k => j < k), F k =
          v ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), hij⟩ := by
        intro k hk
        have hjk : j < k := (Finset.mem_filter.mp hk).2
        have hik : i < k := lt_trans hij hjk
        simp only [F, cPerm_inv_apply, dite_eq_right (not_lt_of_gt hik), dite_eq_right (ne_of_gt hik),
          dite_eq_right (not_lt_of_gt hjk), dite_eq_right (ne_of_gt hjk)]
        exact pairExt_lt eps v hij
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun k : Fin (m + 1) => j < k)).card = m - j.val := by
        have hEq : Finset.univ.filter (fun k : Fin (m + 1) => j < k) = Finset.Ioi j := by ext k; simp
        rw [hEq, Fin.card_Ioi]; omega
      rw [hcard]
    · rw [dite_eq_right hjm, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hjk : j < k := (Finset.mem_filter.mp hk).2
      omega
  rw [h1, h2, h3, h4, h5]

/-- Embed `PairVec m` into `PairVec (m + 1)` by `0` on pairs involving `Fin.last m`. -/
def embedPairZero {m : ℕ} (u : PairVec m) : PairVec (m + 1) :=
  fun p => if h : p.1.2.val < m then
    u ⟨(⟨p.1.1.val, lt_trans p.2 h⟩, ⟨p.1.2.val, h⟩), p.2⟩ else 0

lemma pairExt_embedPairZero {m : ℕ} (eps : ℝ) (u : PairVec m) (i j : Fin (m + 1)) :
    pairExt eps (embedPairZero u) i j =
      if hi : i.val < m then
        if hj : j.val < m then pairExt eps u ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pairExt_lt eps _ hij]
    by_cases hj : j.val < m
    · have hi : i.val < m := lt_trans hij hj
      rw [dite_eq_left hi, dite_eq_left hj, pairExt_lt eps u hij]
      simp [embedPairZero, hj]
    · by_cases hi : i.val < m
      · rw [dite_eq_left hi, dite_eq_right hj]; simp [embedPairZero, hj]
      · rw [dite_eq_right hi]; simp [embedPairZero, hj]
  · rw [pairExt_self]
    split_ifs <;> simp [pairExt_self]
  · rw [pairExt_gt eps _ hji]
    by_cases hi : i.val < m
    · have hj : j.val < m := lt_trans hji hi
      rw [dite_eq_left hi, dite_eq_left hj, pairExt_gt eps u hji]
      simp [embedPairZero, hi]
    · rw [dite_eq_right hi]; simp [embedPairZero, hi]

lemma pairDot_embedPairZero {m : ℕ} (u v : PairVec m) :
    pairDot (embedPairZero u) (embedPairZero v) = pairDot u v := by
  unfold pairDot
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : PairIdx (m + 1) => p.1.2.val < m)]
  have h0 : ∑ p ∈ Finset.univ.filter (fun p : PairIdx (m + 1) => ¬ p.1.2.val < m),
      embedPairZero u p * embedPairZero v p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hnot := (Finset.mem_filter.mp hp).2
    simp [embedPairZero, hnot]
  rw [h0, add_zero]
  refine Finset.sum_bij (fun p hp =>
      ⟨(⟨p.1.1.val, lt_trans p.2 (Finset.mem_filter.mp hp).2⟩,
        ⟨p.1.2.val, (Finset.mem_filter.mp hp).2⟩), p.2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ _ p₂ _ h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) h'))
      (Fin.ext (congrArg (fun x => x.2.val) h'))
  · intro q _
    exact ⟨⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2.isLt⟩, rfl⟩
  · intro p hp
    have hlt := (Finset.mem_filter.mp hp).2
    simp [embedPairZero, hlt]

lemma embedPairZero_mem_U {m : ℕ} {u : PairVec m} (hu : isInU u) :
    isInU (embedPairZero u) := by
  intro i
  unfold vertexSum
  simp_rw [pairExt_embedPairZero]
  by_cases hi : i.val < m
  · rw [Fin.sum_univ_castSucc]
    simp only [dite_eq_left hi, Fin.val_castSucc, Fin.isLt, dite_eq_left, Fin.val_last, lt_irrefl, dite_false,
      add_zero]
    exact hu ⟨i.val, hi⟩
  · simp [hi]

lemma embedPairZero_mem_W {m : ℕ} {u : PairVec m} (hu : isInW u) :
    isInW (embedPairZero u) := by
  intro i
  unfold vertexSum
  simp_rw [pairExt_embedPairZero]
  by_cases hi : i.val < m
  · rw [Fin.sum_univ_castSucc]
    simp only [dite_eq_left hi, Fin.val_castSucc, Fin.isLt, dite_eq_left, Fin.val_last, lt_irrefl, dite_false,
      add_zero]
    exact hu ⟨i.val, hi⟩
  · simp [hi]

lemma embedAlg_rhoPair_embedPairZero {m : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (a : MonoidAlgebra ℝ (Equiv.Perm (Fin m))) (u : PairVec m) :
    evalRep (rhoPair (m + 1) eps heps) (embedAlg ℝ a) (embedPairZero u) =
      embedPairZero (evalRep (rhoPair m eps heps) a u) := by
  have hperm : ∀ (v : Equiv.Perm (Fin m)) (y : PairVec m),
      rhoPair (m + 1) eps heps (embedPerm v) (embedPairZero y) =
        embedPairZero (rhoPair m eps heps v y) := by
    intro v y
    funext p
    change pairExt eps (embedPairZero y) ((embedPerm v)⁻¹ p.1.1) ((embedPerm v)⁻¹ p.1.2) =
      embedPairZero (rhoPair m eps heps v y) p
    rw [← embedPerm_inv, pairExt_embedPairZero]
    by_cases h2 : p.1.2.val < m
    · have h1 : p.1.1.val < m := lt_trans p.2 h2
      have hp1 : p.1.1 = (⟨p.1.1.val, h1⟩ : Fin m).castSucc := Fin.ext rfl
      have hp2 : p.1.2 = (⟨p.1.2.val, h2⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hp1, hp2, embedPerm_castSucc, embedPerm_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, dite_eq_left, embedPairZero, dite_eq_left h2]
      rfl
    · have hp2 : p.1.2 = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hp2, embedPerm_last]
      simp [embedPairZero, h2]
  unfold embedAlg
  rw [evalRep_sum]
  simp_rw [evalRep_single]
  funext p
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hperm]
  by_cases h2 : p.1.2.val < m
  · simp only [embedPairZero, dite_eq_left h2, evalRep, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · simp [embedPairZero, h2]

lemma jmElem_rhoPair_embedPairZero {m : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    {u : PairVec m} (hu : ∀ i : Fin m, vertexSum eps u i = 0) :
    evalRep (rhoPair (m + 1) eps heps) (jmElem ℝ m) (embedPairZero u) =
      ((m : ℝ) - 2) • embedPairZero u := by
  unfold jmElem
  rw [evalRep_sum]
  simp_rw [evalRep_single, one_smul]
  funext p
  simp only [LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ k : Fin m, pairExt eps (embedPairZero u)
    ((Equiv.swap k.castSucc (Fin.last m))⁻¹ p.1.1)
    ((Equiv.swap k.castSucc (Fin.last m))⁻¹ p.1.2) = ((m : ℝ) - 2) * embedPairZero u p
  have hinv : ∀ k : Fin m, (Equiv.swap k.castSucc (Fin.last m))⁻¹ =
      Equiv.swap k.castSucc (Fin.last m) := fun k => by rw [Equiv.Perm.inv_def, Equiv.symm_swap]
  simp_rw [hinv, pairExt_embedPairZero]
  by_cases h2 : p.1.2.val < m
  · have h1 : p.1.1.val < m := lt_trans p.2 h2
    let i' : Fin m := ⟨p.1.1.val, h1⟩
    let j' : Fin m := ⟨p.1.2.val, h2⟩
    have hij' : i' < j' := p.2
    have hpi : p.1.1 = i'.castSucc := Fin.ext rfl
    have hpj : p.1.2 = j'.castSucc := Fin.ext rfl
    rw [hpi, hpj]
    have hterm : ∀ k : Fin m,
        (if hi : (Equiv.swap k.castSucc (Fin.last m) i'.castSucc).val < m then
          if hj : (Equiv.swap k.castSucc (Fin.last m) j'.castSucc).val < m then
            pairExt eps u ⟨_, hi⟩ ⟨_, hj⟩ else 0 else 0) =
        if k ≠ i' ∧ k ≠ j' then u ⟨(i', j'), hij'⟩ else 0 := by
      intro k
      by_cases hki : k = i'
      · subst hki; simp [Equiv.swap_apply_left]
      · by_cases hkj : k = j'
        · subst hkj; simp [Equiv.swap_apply_left]
        · have h1a : i'.castSucc ≠ k.castSucc := fun h => hki (Fin.castSucc_injective m h.symm)
          have h1b : i'.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i'
          have h2a : j'.castSucc ≠ k.castSucc := fun h => hkj (Fin.castSucc_injective m h.symm)
          have h2b : j'.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j'
          rw [Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_of_ne_of_ne h2a h2b,
            ite_eq_left ⟨hki, hkj⟩]
          simp only [Fin.val_castSucc, Fin.isLt, dite_eq_left]
          exact pairExt_lt eps u hij'
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun k : Fin m => k ≠ i' ∧ k ≠ j')).card = m - 2 := by
      have hEq : Finset.univ.filter (fun k : Fin m => k ≠ i' ∧ k ≠ j') =
          (Finset.univ.erase i').erase j' := by
        ext k; simp [and_comm]
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hij', Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hm2 : 2 ≤ m := by omega
    rw [hcard, Nat.cast_sub hm2]
    simp [embedPairZero, h2, i', j']
  · have hpj : p.1.2 = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    have h1 : p.1.1.val < m := by have := p.2; omega
    let i' : Fin m := ⟨p.1.1.val, h1⟩
    have hpi : p.1.1 = i'.castSucc := Fin.ext rfl
    rw [hpi, hpj]
    simp only [embedPairZero, dite_eq_right h2, mul_zero]
    have hterm : ∀ k : Fin m,
        (if hi : (Equiv.swap k.castSucc (Fin.last m) i'.castSucc).val < m then
          if hj : (Equiv.swap k.castSucc (Fin.last m) (Fin.last m)).val < m then
            pairExt eps u ⟨_, hi⟩ ⟨_, hj⟩ else 0 else 0) =
        pairExt eps u i' k := by
      intro k
      by_cases hki : k = i'
      · subst hki; simp [Equiv.swap_apply_left, pairExt_self]
      · have h1a : i'.castSucc ≠ k.castSucc := fun h => hki (Fin.castSucc_injective m h.symm)
        have h1b : i'.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i'
        rw [Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_right]
        simp
    simp_rw [hterm]
    exact hu i'

/-- Embed `V_0(m)` into `U_{m + 1}` via `(i, j) ↦ b_i + b_j` (`j < m`) and `(i, m) ↦ -(m - 2) b_i`. -/
def embedV0ToU (m : ℕ) (b : Fin m → ℝ) : PairVec (m + 1) :=
  fun p =>
    if h : p.1.2.val < m then b ⟨p.1.1.val, lt_trans p.2 h⟩ + b ⟨p.1.2.val, h⟩
    else -((m : ℝ) - 2) * b ⟨p.1.1.val, by have := p.2; omega⟩

/-- Embed `V_0(m)` into `W_{m + 1}` via `(i, j) ↦ b_i - b_j` (`j < m`) and `(i, m) ↦ -m b_i`. -/
def embedV0ToW (m : ℕ) (b : Fin m → ℝ) : PairVec (m + 1) :=
  fun p =>
    if h : p.1.2.val < m then b ⟨p.1.1.val, lt_trans p.2 h⟩ - b ⟨p.1.2.val, h⟩
    else -(m : ℝ) * b ⟨p.1.1.val, by have := p.2; omega⟩

lemma pairExt_embedV0ToU {m : ℕ} (b : Fin m → ℝ) (i j : Fin (m + 1)) (hij : i ≠ j) :
    pairExt 1 (embedV0ToU m b) i j =
      if hi : i.val < m then
        if hj : j.val < m then b ⟨i.val, hi⟩ + b ⟨j.val, hj⟩
        else -((m : ℝ) - 2) * b ⟨i.val, hi⟩
      else -((m : ℝ) - 2) * b ⟨j.val, by omega⟩ := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [pairExt_lt 1 _ hlt]
    have hi : i.val < m := by omega
    rw [dite_eq_left hi]
    by_cases hj : j.val < m
    · simp [embedV0ToU, hj]
    · simp [embedV0ToU, hj]
  · rw [pairExt_gt 1 _ hgt, one_mul]
    have hj : j.val < m := by omega
    by_cases hi : i.val < m
    · simp [embedV0ToU, hi, hj, add_comm]
    · simp [embedV0ToU, hi]

lemma pairExt_embedV0ToW {m : ℕ} (b : Fin m → ℝ) (i j : Fin (m + 1)) (hij : i ≠ j) :
    pairExt (-1) (embedV0ToW m b) i j =
      if hi : i.val < m then
        if hj : j.val < m then b ⟨i.val, hi⟩ - b ⟨j.val, hj⟩
        else -(m : ℝ) * b ⟨i.val, hi⟩
      else (m : ℝ) * b ⟨j.val, by omega⟩ := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [pairExt_lt (-1) _ hlt]
    have hi : i.val < m := by omega
    rw [dite_eq_left hi]
    by_cases hj : j.val < m
    · simp [embedV0ToW, hj]
    · simp [embedV0ToW, hj]
  · rw [pairExt_gt (-1) _ hgt]
    have hj : j.val < m := by omega
    by_cases hi : i.val < m
    · simp only [dite_eq_left hi, dite_eq_left hj, embedV0ToW]; ring
    · simp only [dite_eq_right hi, embedV0ToW]; ring

lemma pairExt_embedV0ToU_castSucc_castSucc {m : ℕ} (b : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    pairExt 1 (embedV0ToU m b) i.castSucc j.castSucc = b i + b j := by
  rw [pairExt_embedV0ToU b _ _ (fun h => hij (Fin.castSucc_injective m h))]
  simp

lemma pairExt_embedV0ToU_castSucc_last {m : ℕ} (b : Fin m → ℝ) (i : Fin m) :
    pairExt 1 (embedV0ToU m b) i.castSucc (Fin.last m) = -((m : ℝ) - 2) * b i := by
  rw [pairExt_embedV0ToU b _ _ (Fin.castSucc_ne_last i)]
  simp

lemma pairExt_embedV0ToU_last_castSucc {m : ℕ} (b : Fin m → ℝ) (i : Fin m) :
    pairExt 1 (embedV0ToU m b) (Fin.last m) i.castSucc = -((m : ℝ) - 2) * b i := by
  rw [pairExt_embedV0ToU b _ _ (Fin.castSucc_ne_last i).symm]
  simp

lemma pairExt_embedV0ToW_castSucc_castSucc {m : ℕ} (b : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    pairExt (-1) (embedV0ToW m b) i.castSucc j.castSucc = b i - b j := by
  rw [pairExt_embedV0ToW b _ _ (fun h => hij (Fin.castSucc_injective m h))]
  simp

lemma pairExt_embedV0ToW_castSucc_last {m : ℕ} (b : Fin m → ℝ) (i : Fin m) :
    pairExt (-1) (embedV0ToW m b) i.castSucc (Fin.last m) = -(m : ℝ) * b i := by
  rw [pairExt_embedV0ToW b _ _ (Fin.castSucc_ne_last i)]
  simp

lemma pairExt_embedV0ToW_last_castSucc {m : ℕ} (b : Fin m → ℝ) (i : Fin m) :
    pairExt (-1) (embedV0ToW m b) (Fin.last m) i.castSucc = (m : ℝ) * b i := by
  rw [pairExt_embedV0ToW b _ _ (Fin.castSucc_ne_last i).symm]
  simp

lemma embedV0ToU_mem_U {m : ℕ} {b : Fin m → ℝ} (hb : isInV0 b) :
    isInU (embedV0ToU m b) := by
  intro i
  unfold vertexSum
  by_cases hi : i.val < m
  · let i' : Fin m := ⟨i.val, hi⟩
    have hieq : i = i'.castSucc := Fin.ext rfl
    rw [hieq, Fin.sum_univ_castSucc, pairExt_embedV0ToU_castSucc_last]
    have hsum : ∑ j : Fin m, pairExt 1 (embedV0ToU m b) i'.castSucc j.castSucc =
        ((m : ℝ) - 2) * b i' := by
      have hterm : ∀ j : Fin m, pairExt 1 (embedV0ToU m b) i'.castSucc j.castSucc =
          if j = i' then 0 else b i' + b j := by
        intro j
        by_cases hji : j = i'
        · subst hji; simp [pairExt_self]
        · rw [ite_eq_right hji, pairExt_embedV0ToU_castSucc_castSucc b (Ne.symm hji)]
      simp_rw [hterm]
      have hsum_all : (∑ j : Fin m, if j = i' then (0 : ℝ) else b i' + b j) + (b i' + b i') =
          ∑ j : Fin m, (b i' + b j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i')]
        have h0 : (if i' = i' then (0 : ℝ) else b i' + b i') = 0 := ite_eq_left rfl
        rw [h0, zero_add]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i')]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
      have hrhs : ∑ j : Fin m, (b i' + b j) = (m : ℝ) * b i' := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hb, add_zero]
      linarith
    linarith
  · have hieq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [hieq, Fin.sum_univ_castSucc, pairExt_self, add_zero]
    simp_rw [pairExt_embedV0ToU_last_castSucc]
    rw [← Finset.mul_sum, hb, mul_zero]

lemma embedV0ToW_mem_W {m : ℕ} {b : Fin m → ℝ} (hb : isInV0 b) :
    isInW (embedV0ToW m b) := by
  intro i
  unfold vertexSum
  by_cases hi : i.val < m
  · let i' : Fin m := ⟨i.val, hi⟩
    have hieq : i = i'.castSucc := Fin.ext rfl
    rw [hieq, Fin.sum_univ_castSucc, pairExt_embedV0ToW_castSucc_last]
    have hsum : ∑ j : Fin m, pairExt (-1) (embedV0ToW m b) i'.castSucc j.castSucc =
        (m : ℝ) * b i' := by
      have hterm : ∀ j : Fin m, pairExt (-1) (embedV0ToW m b) i'.castSucc j.castSucc =
          b i' - b j := by
        intro j
        by_cases hji : j = i'
        · subst hji; simp [pairExt_self]
        · exact pairExt_embedV0ToW_castSucc_castSucc b (Ne.symm hji)
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hb, sub_zero]
    linarith
  · have hieq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [hieq, Fin.sum_univ_castSucc, pairExt_self, add_zero]
    simp_rw [pairExt_embedV0ToW_last_castSucc]
    rw [← Finset.mul_sum, hb, mul_zero]

lemma embedAlg_rhoPair_embedV0ToU {m : ℕ} (a : MonoidAlgebra ℝ (Equiv.Perm (Fin m)))
    (b : Fin m → ℝ) :
    evalRep (rhoPair (m + 1) 1 (by norm_num)) (embedAlg ℝ a) (embedV0ToU m b) =
      embedV0ToU m (evalRep (rhoStd m) a b) := by
  have hperm : ∀ (v : Equiv.Perm (Fin m)) (y : Fin m → ℝ),
      rhoPair (m + 1) 1 (by norm_num) (embedPerm v) (embedV0ToU m y) =
        embedV0ToU m (rhoStd m v y) := by
    intro v y
    funext p
    change pairExt 1 (embedV0ToU m y) ((embedPerm v)⁻¹ p.1.1) ((embedPerm v)⁻¹ p.1.2) = _
    rw [← embedPerm_inv]
    by_cases h2 : p.1.2.val < m
    · have h1 : p.1.1.val < m := lt_trans p.2 h2
      let i' : Fin m := ⟨p.1.1.val, h1⟩
      let j' : Fin m := ⟨p.1.2.val, h2⟩
      have hp1 : p.1.1 = i'.castSucc := Fin.ext rfl
      have hp2 : p.1.2 = j'.castSucc := Fin.ext rfl
      have hne : v⁻¹ i' ≠ v⁻¹ j' := fun h =>
        (ne_of_lt p.2) (Fin.ext (show p.1.1.val = p.1.2.val from congrArg (Fin.val (n := m)) (v⁻¹.injective h)))
      rw [hp1, hp2, embedPerm_castSucc, embedPerm_castSucc,
        pairExt_embedV0ToU_castSucc_castSucc y hne]
      simp only [embedV0ToU, dite_eq_left h2]
      rfl
    · have h1 : p.1.1.val < m := by have := p.2; omega
      let i' : Fin m := ⟨p.1.1.val, h1⟩
      have hp1 : p.1.1 = i'.castSucc := Fin.ext rfl
      have hp2 : p.1.2 = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hp1, hp2, embedPerm_castSucc, embedPerm_last, pairExt_embedV0ToU_castSucc_last]
      simp only [embedV0ToU, dite_eq_right h2]
      rfl
  unfold embedAlg
  rw [evalRep_sum]
  simp_rw [evalRep_single]
  funext p
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hperm]
  by_cases h2 : p.1.2.val < m
  · simp only [embedV0ToU, dite_eq_left h2, evalRep, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  · simp only [embedV0ToU, dite_eq_right h2, evalRep, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring

lemma embedAlg_rhoPair_embedV0ToW {m : ℕ} (a : MonoidAlgebra ℝ (Equiv.Perm (Fin m)))
    (b : Fin m → ℝ) :
    evalRep (rhoPair (m + 1) (-1) (by norm_num)) (embedAlg ℝ a) (embedV0ToW m b) =
      embedV0ToW m (evalRep (rhoStd m) a b) := by
  have hperm : ∀ (v : Equiv.Perm (Fin m)) (y : Fin m → ℝ),
      rhoPair (m + 1) (-1) (by norm_num) (embedPerm v) (embedV0ToW m y) =
        embedV0ToW m (rhoStd m v y) := by
    intro v y
    funext p
    change pairExt (-1) (embedV0ToW m y) ((embedPerm v)⁻¹ p.1.1) ((embedPerm v)⁻¹ p.1.2) = _
    rw [← embedPerm_inv]
    by_cases h2 : p.1.2.val < m
    · have h1 : p.1.1.val < m := lt_trans p.2 h2
      let i' : Fin m := ⟨p.1.1.val, h1⟩
      let j' : Fin m := ⟨p.1.2.val, h2⟩
      have hp1 : p.1.1 = i'.castSucc := Fin.ext rfl
      have hp2 : p.1.2 = j'.castSucc := Fin.ext rfl
      have hne : v⁻¹ i' ≠ v⁻¹ j' := fun h =>
        (ne_of_lt p.2) (Fin.ext (show p.1.1.val = p.1.2.val from congrArg (Fin.val (n := m)) (v⁻¹.injective h)))
      rw [hp1, hp2, embedPerm_castSucc, embedPerm_castSucc,
        pairExt_embedV0ToW_castSucc_castSucc y hne]
      simp only [embedV0ToW, dite_eq_left h2]
      rfl
    · have h1 : p.1.1.val < m := by have := p.2; omega
      let i' : Fin m := ⟨p.1.1.val, h1⟩
      have hp1 : p.1.1 = i'.castSucc := Fin.ext rfl
      have hp2 : p.1.2 = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hp1, hp2, embedPerm_castSucc, embedPerm_last, pairExt_embedV0ToW_castSucc_last]
      simp only [embedV0ToW, dite_eq_right h2]
      rfl
  unfold embedAlg
  rw [evalRep_sum]
  simp_rw [evalRep_single]
  funext p
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hperm]
  by_cases h2 : p.1.2.val < m
  · simp only [embedV0ToW, dite_eq_left h2, evalRep, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  · simp only [embedV0ToW, dite_eq_right h2, evalRep, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring

lemma jmElem_rhoPair_embedV0ToU {m : ℕ} {b : Fin m → ℝ} (hb : isInV0 b) :
    evalRep (rhoPair (m + 1) 1 (by norm_num)) (jmElem ℝ m) (embedV0ToU m b) = 0 := by
  unfold jmElem
  rw [evalRep_sum]
  simp_rw [evalRep_single, one_smul]
  funext p
  simp only [LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply]
  change ∑ k : Fin m, pairExt 1 (embedV0ToU m b)
    ((Equiv.swap k.castSucc (Fin.last m))⁻¹ p.1.1)
    ((Equiv.swap k.castSucc (Fin.last m))⁻¹ p.1.2) = 0
  have hinv : ∀ k : Fin m, (Equiv.swap k.castSucc (Fin.last m))⁻¹ =
      Equiv.swap k.castSucc (Fin.last m) := fun k => by rw [Equiv.Perm.inv_def, Equiv.symm_swap]
  simp_rw [hinv]
  by_cases h2 : p.1.2.val < m
  · have h1 : p.1.1.val < m := lt_trans p.2 h2
    let i' : Fin m := ⟨p.1.1.val, h1⟩
    let j' : Fin m := ⟨p.1.2.val, h2⟩
    have hij' : i' ≠ j' := ne_of_lt p.2
    have hpi : p.1.1 = i'.castSucc := Fin.ext rfl
    have hpj : p.1.2 = j'.castSucc := Fin.ext rfl
    rw [hpi, hpj]
    have hterm : ∀ k : Fin m,
        pairExt 1 (embedV0ToU m b)
          (Equiv.swap k.castSucc (Fin.last m) i'.castSucc)
          (Equiv.swap k.castSucc (Fin.last m) j'.castSucc) =
        if k = i' then -((m : ℝ) - 2) * b j'
        else if k = j' then -((m : ℝ) - 2) * b i'
        else b i' + b j' := by
      intro k
      by_cases hki : k = i'
      · subst hki
        have h1b : j'.castSucc ≠ i'.castSucc := fun h => hij' (Fin.castSucc_injective m h.symm)
        rw [ite_eq_left rfl, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h1b (Fin.castSucc_ne_last j'),
          pairExt_embedV0ToU_last_castSucc]
      · by_cases hkj : k = j'
        · subst hkj
          have h1a : i'.castSucc ≠ j'.castSucc := fun h => hij' (Fin.castSucc_injective m h)
          rw [ite_eq_right hki, ite_eq_left rfl, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h1a (Fin.castSucc_ne_last i'),
            pairExt_embedV0ToU_castSucc_last]
        · have h1a : i'.castSucc ≠ k.castSucc := fun h => hki (Fin.castSucc_injective m h.symm)
          have h2a : j'.castSucc ≠ k.castSucc := fun h => hkj (Fin.castSucc_injective m h.symm)
          rw [ite_eq_right hki, ite_eq_right hkj,
            Equiv.swap_apply_of_ne_of_ne h1a (Fin.castSucc_ne_last i'),
            Equiv.swap_apply_of_ne_of_ne h2a (Fin.castSucc_ne_last j'),
            pairExt_embedV0ToU_castSucc_castSucc b hij']
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'), ite_eq_left rfl]
    have hj_mem : j' ∈ Finset.univ.erase i' := Finset.mem_erase.mpr ⟨hij'.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hj_mem, ite_eq_right hij'.symm, ite_eq_left rfl]
    have hrest : ∑ k ∈ (Finset.univ.erase i').erase j',
        (if k = i' then -((m : ℝ) - 2) * b j' else if k = j' then -((m : ℝ) - 2) * b i' else b i' + b j') =
        ((m : ℝ) - 2) * (b i' + b j') := by
      have hc : ∀ k ∈ (Finset.univ.erase i').erase j',
          (if k = i' then -((m : ℝ) - 2) * b j' else if k = j' then -((m : ℝ) - 2) * b i' else b i' + b j') =
          b i' + b j' := by
        intro k hk
        have hkj := Finset.ne_of_mem_erase hk
        have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        rw [ite_eq_right hki, ite_eq_right hkj]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hm2 : 2 ≤ m := by omega
      rw [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub hm2]; push_cast; ring
    rw [hrest]; ring
  · have h1 : p.1.1.val < m := by have := p.2; omega
    let i' : Fin m := ⟨p.1.1.val, h1⟩
    have hpi : p.1.1 = i'.castSucc := Fin.ext rfl
    have hpj : p.1.2 = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [hpi, hpj]
    have hterm : ∀ k : Fin m,
        pairExt 1 (embedV0ToU m b)
          (Equiv.swap k.castSucc (Fin.last m) i'.castSucc)
          (Equiv.swap k.castSucc (Fin.last m) (Fin.last m)) =
        if k = i' then -((m : ℝ) - 2) * b i' else b i' + b k := by
      intro k
      rw [Equiv.swap_apply_right]
      by_cases hki : k = i'
      · subst hki; rw [ite_eq_left rfl, Equiv.swap_apply_left, pairExt_embedV0ToU_last_castSucc]
      · have h1a : i'.castSucc ≠ k.castSucc := fun h => hki (Fin.castSucc_injective m h.symm)
        rw [ite_eq_right hki, Equiv.swap_apply_of_ne_of_ne h1a (Fin.castSucc_ne_last i'),
          pairExt_embedV0ToU_castSucc_castSucc b (Ne.symm hki)]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'), ite_eq_left rfl]
    have hrest : ∑ k ∈ Finset.univ.erase i', (if k = i' then -((m : ℝ) - 2) * b i' else b i' + b k) =
        ((m : ℝ) - 2) * b i' := by
      have hc : ∀ k ∈ Finset.univ.erase i',
          (if k = i' then -((m : ℝ) - 2) * b i' else b i' + b k) = b i' + b k :=
        fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hsum_er : ∑ k ∈ Finset.univ.erase i', b k = -b i' := by
        have h := hb; unfold isInV0 at h
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i')] at h; linarith
      have hm1 : 1 ≤ m := by omega
      rw [hsum_er, Nat.cast_sub hm1]; push_cast; ring
    rw [hrest]; ring

lemma jmElem_rhoPair_embedV0ToW {m : ℕ} {b : Fin m → ℝ} (hb : isInV0 b) :
    evalRep (rhoPair (m + 1) (-1) (by norm_num)) (jmElem ℝ m) (embedV0ToW m b) =
      (-2 : ℝ) • embedV0ToW m b := by
  unfold jmElem
  rw [evalRep_sum]
  simp_rw [evalRep_single, one_smul]
  funext p
  simp only [LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ k : Fin m, pairExt (-1) (embedV0ToW m b)
    ((Equiv.swap k.castSucc (Fin.last m))⁻¹ p.1.1)
    ((Equiv.swap k.castSucc (Fin.last m))⁻¹ p.1.2) = (-2 : ℝ) * embedV0ToW m b p
  have hinv : ∀ k : Fin m, (Equiv.swap k.castSucc (Fin.last m))⁻¹ =
      Equiv.swap k.castSucc (Fin.last m) := fun k => by rw [Equiv.Perm.inv_def, Equiv.symm_swap]
  simp_rw [hinv]
  by_cases h2 : p.1.2.val < m
  · have h1 : p.1.1.val < m := lt_trans p.2 h2
    let i' : Fin m := ⟨p.1.1.val, h1⟩
    let j' : Fin m := ⟨p.1.2.val, h2⟩
    have hij' : i' ≠ j' := ne_of_lt p.2
    have hpi : p.1.1 = i'.castSucc := Fin.ext rfl
    have hpj : p.1.2 = j'.castSucc := Fin.ext rfl
    rw [hpi, hpj]
    have hterm : ∀ k : Fin m,
        pairExt (-1) (embedV0ToW m b)
          (Equiv.swap k.castSucc (Fin.last m) i'.castSucc)
          (Equiv.swap k.castSucc (Fin.last m) j'.castSucc) =
        if k = i' then (m : ℝ) * b j'
        else if k = j' then -(m : ℝ) * b i'
        else b i' - b j' := by
      intro k
      by_cases hki : k = i'
      · subst hki
        have h1b : j'.castSucc ≠ i'.castSucc := fun h => hij' (Fin.castSucc_injective m h.symm)
        rw [ite_eq_left rfl, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h1b (Fin.castSucc_ne_last j'),
          pairExt_embedV0ToW_last_castSucc]
      · by_cases hkj : k = j'
        · subst hkj
          have h1a : i'.castSucc ≠ j'.castSucc := fun h => hij' (Fin.castSucc_injective m h)
          rw [ite_eq_right hki, ite_eq_left rfl, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h1a (Fin.castSucc_ne_last i'),
            pairExt_embedV0ToW_castSucc_last]
        · have h1a : i'.castSucc ≠ k.castSucc := fun h => hki (Fin.castSucc_injective m h.symm)
          have h2a : j'.castSucc ≠ k.castSucc := fun h => hkj (Fin.castSucc_injective m h.symm)
          rw [ite_eq_right hki, ite_eq_right hkj,
            Equiv.swap_apply_of_ne_of_ne h1a (Fin.castSucc_ne_last i'),
            Equiv.swap_apply_of_ne_of_ne h2a (Fin.castSucc_ne_last j'),
            pairExt_embedV0ToW_castSucc_castSucc b hij']
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'), ite_eq_left rfl]
    have hj_mem : j' ∈ Finset.univ.erase i' := Finset.mem_erase.mpr ⟨hij'.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hj_mem, ite_eq_right hij'.symm, ite_eq_left rfl]
    have hrest : ∑ k ∈ (Finset.univ.erase i').erase j',
        (if k = i' then (m : ℝ) * b j' else if k = j' then -(m : ℝ) * b i' else b i' - b j') =
        ((m : ℝ) - 2) * (b i' - b j') := by
      have hc : ∀ k ∈ (Finset.univ.erase i').erase j',
          (if k = i' then (m : ℝ) * b j' else if k = j' then -(m : ℝ) * b i' else b i' - b j') =
          b i' - b j' := by
        intro k hk
        rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),
          ite_eq_right (Finset.ne_of_mem_erase hk)]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hm2 : 2 ≤ m := by omega
      rw [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub hm2]; push_cast; ring
    rw [hrest]; simp only [embedV0ToW, dite_eq_left h2, i', j']; ring
  · have h1 : p.1.1.val < m := by have := p.2; omega
    let i' : Fin m := ⟨p.1.1.val, h1⟩
    have hpi : p.1.1 = i'.castSucc := Fin.ext rfl
    have hpj : p.1.2 = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [hpi, hpj]
    have hterm : ∀ k : Fin m,
        pairExt (-1) (embedV0ToW m b)
          (Equiv.swap k.castSucc (Fin.last m) i'.castSucc)
          (Equiv.swap k.castSucc (Fin.last m) (Fin.last m)) =
        if k = i' then (m : ℝ) * b i' else b i' - b k := by
      intro k
      rw [Equiv.swap_apply_right]
      by_cases hki : k = i'
      · subst hki; rw [ite_eq_left rfl, Equiv.swap_apply_left, pairExt_embedV0ToW_last_castSucc]
      · have h1a : i'.castSucc ≠ k.castSucc := fun h => hki (Fin.castSucc_injective m h.symm)
        rw [ite_eq_right hki, Equiv.swap_apply_of_ne_of_ne h1a (Fin.castSucc_ne_last i'),
          pairExt_embedV0ToW_castSucc_castSucc b (Ne.symm hki)]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'), ite_eq_left rfl]
    have hrest : ∑ k ∈ Finset.univ.erase i', (if k = i' then (m : ℝ) * b i' else b i' - b k) =
        (m : ℝ) * b i' := by
      have hc : ∀ k ∈ Finset.univ.erase i',
          (if k = i' then (m : ℝ) * b i' else b i' - b k) = b i' - b k :=
        fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)
      rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hsum_er : ∑ k ∈ Finset.univ.erase i', b k = -b i' := by
        have h := hb; unfold isInV0 at h
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i')] at h; linarith
      have hm1 : 1 ≤ m := by omega
      rw [hsum_er, Nat.cast_sub hm1]; push_cast; ring
    rw [hrest]; simp only [embedV0ToW, dite_eq_right h2, i']; ring

/-! ### Inner Products and Decomposition for `U_{m+1}` and `W_{m+1}` -/

lemma pairDot_embedPairZero_embedV0ToU {m : ℕ} {u : PairVec m} (hu : isInU u) (b : Fin m → ℝ) :
    pairDot (embedPairZero u) (embedV0ToU m b) = 0 := by
  unfold pairDot
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : PairIdx (m + 1) => p.1.2.val < m)]
  have h0 : ∑ p ∈ Finset.univ.filter (fun p : PairIdx (m + 1) => ¬ p.1.2.val < m),
      embedPairZero u p * embedV0ToU m b p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [embedPairZero, dite_eq_right (Finset.mem_filter.mp hp).2, zero_mul]
  rw [h0, add_zero]
  have hbij : (∑ p ∈ Finset.univ.filter (fun p : PairIdx (m + 1) => p.1.2.val < m),
      embedPairZero u p * embedV0ToU m b p) =
      pairDot (fun q : PairIdx m => b q.1.1 + b q.1.2) u := by
    unfold pairDot
    refine Finset.sum_bij (fun p hp =>
        ⟨(⟨p.1.1.val, lt_trans p.2 (Finset.mem_filter.mp hp).2⟩,
          ⟨p.1.2.val, (Finset.mem_filter.mp hp).2⟩), p.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) h'))
        (Fin.ext (congrArg (fun x => x.2.val) h'))
    · intro q _
      exact ⟨⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2.isLt⟩, rfl⟩
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [embedPairZero, embedV0ToU, dite_eq_left hlt]
      rw [mul_comm]
  rw [hbij]
  exact pairDot_additive_eq_zero_of_mem_U b hu

lemma pairDot_embedPairZero_embedV0ToW {m : ℕ} {u : PairVec m} (hu : isInW u) (b : Fin m → ℝ) :
    pairDot (embedPairZero u) (embedV0ToW m b) = 0 := by
  unfold pairDot
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : PairIdx (m + 1) => p.1.2.val < m)]
  have h0 : ∑ p ∈ Finset.univ.filter (fun p : PairIdx (m + 1) => ¬ p.1.2.val < m),
      embedPairZero u p * embedV0ToW m b p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [embedPairZero, dite_eq_right (Finset.mem_filter.mp hp).2, zero_mul]
  rw [h0, add_zero]
  have hbij : (∑ p ∈ Finset.univ.filter (fun p : PairIdx (m + 1) => p.1.2.val < m),
      embedPairZero u p * embedV0ToW m b p) =
      pairDot (fun q : PairIdx m => b q.1.1 - b q.1.2) u := by
    unfold pairDot
    refine Finset.sum_bij (fun p hp =>
        ⟨(⟨p.1.1.val, lt_trans p.2 (Finset.mem_filter.mp hp).2⟩,
          ⟨p.1.2.val, (Finset.mem_filter.mp hp).2⟩), p.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) h'))
        (Fin.ext (congrArg (fun x => x.2.val) h'))
    · intro q _
      exact ⟨⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2.isLt⟩, rfl⟩
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [embedPairZero, embedV0ToW, dite_eq_left hlt]
      rw [mul_comm]
  rw [hbij]
  exact pairDot_gradient_eq_zero_of_mem_W b hu

lemma sum_pairIdx_add_mul {m : ℕ} {b₁ b₂ : Fin m → ℝ} (hb₁ : isInV0 b₁) (hb₂ : isInV0 b₂) :
    2 * (∑ q : PairIdx m, (b₁ q.1.1 + b₁ q.1.2) * (b₂ q.1.1 + b₂ q.1.2)) =
      2 * ((m : ℝ) - 2) * stdDot b₁ b₂ := by
  have hdouble : 2 * (∑ q : PairIdx m, (b₁ q.1.1 + b₁ q.1.2) * (b₂ q.1.1 + b₂ q.1.2)) =
      (∑ i : Fin m, ∑ j : Fin m, (b₁ i + b₁ j) * (b₂ i + b₂ j)) -
      ∑ i : Fin m, (2 * b₁ i) * (2 * b₂ i) := by
    have hsplit : (∑ i : Fin m, ∑ j : Fin m, (b₁ i + b₁ j) * (b₂ i + b₂ j)) =
        (∑ p : Fin m × Fin m, if p.1 < p.2 then (b₁ p.1 + b₁ p.2) * (b₂ p.1 + b₂ p.2) else 0) +
        (∑ p : Fin m × Fin m, if p.2 < p.1 then (b₁ p.1 + b₁ p.2) * (b₂ p.1 + b₂ p.2) else 0) +
        (∑ p : Fin m × Fin m, if p.1 = p.2 then (b₁ p.1 + b₁ p.2) * (b₂ p.1 + b₂ p.2) else 0) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp [heq]
      · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    rw [hsplit]
    have hA : (∑ p : Fin m × Fin m, if p.1 < p.2 then (b₁ p.1 + b₁ p.2) * (b₂ p.1 + b₂ p.2) else 0) =
        ∑ q : PairIdx m, (b₁ q.1.1 + b₁ q.1.2) * (b₂ q.1.1 + b₂ q.1.2) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro q _; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro _ _; rfl
    have hB : (∑ p : Fin m × Fin m, if p.2 < p.1 then (b₁ p.1 + b₁ p.2) * (b₂ p.1 + b₂ p.2) else 0) =
        ∑ q : PairIdx m, (b₁ q.1.1 + b₁ q.1.2) * (b₂ q.1.1 + b₂ q.1.2) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; have h' := congrArg Subtype.val h
        exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
      · intro q _; exact ⟨(q.1.2, q.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro _ _; ring
    have hC : (∑ p : Fin m × Fin m, if p.1 = p.2 then (b₁ p.1 + b₁ p.2) * (b₂ p.1 + b₂ p.2) else 0) =
        ∑ i : Fin m, (2 * b₁ i) * (2 * b₂ i) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB, hC]; ring
  rw [hdouble]
  have hexp : ∑ i : Fin m, ∑ j : Fin m, (b₁ i + b₁ j) * (b₂ i + b₂ j) =
      2 * (m : ℝ) * stdDot b₁ b₂ := by
    have hinner : ∀ i : Fin m, ∑ j : Fin m, (b₁ i + b₁ j) * (b₂ i + b₂ j) =
        (m : ℝ) * (b₁ i * b₂ i) + stdDot b₁ b₂ := by
      intro i
      have hterm : ∀ j : Fin m, (b₁ i + b₁ j) * (b₂ i + b₂ j) =
          (b₁ i * b₂ i + b₁ j * b₂ j) + (b₁ i * b₂ j + b₁ j * b₂ i) := fun _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hb₂, mul_zero, ← Finset.sum_mul, hb₁, zero_mul, add_zero, add_zero]
      rfl
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold stdDot; ring
  have hdiag : ∑ i : Fin m, (2 * b₁ i) * (2 * b₂ i) = 4 * stdDot b₁ b₂ := by
    unfold stdDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp, hdiag]; ring

lemma sum_pairIdx_sub_mul {m : ℕ} {b₁ b₂ : Fin m → ℝ} (hb₁ : isInV0 b₁) (hb₂ : isInV0 b₂) :
    2 * (∑ q : PairIdx m, (b₁ q.1.1 - b₁ q.1.2) * (b₂ q.1.1 - b₂ q.1.2)) =
      2 * (m : ℝ) * stdDot b₁ b₂ := by
  have hdouble : 2 * (∑ q : PairIdx m, (b₁ q.1.1 - b₁ q.1.2) * (b₂ q.1.1 - b₂ q.1.2)) =
      ∑ i : Fin m, ∑ j : Fin m, (b₁ i - b₁ j) * (b₂ i - b₂ j) := by
    have hsplit : (∑ i : Fin m, ∑ j : Fin m, (b₁ i - b₁ j) * (b₂ i - b₂ j)) =
        (∑ p : Fin m × Fin m, if p.1 < p.2 then (b₁ p.1 - b₁ p.2) * (b₂ p.1 - b₂ p.2) else 0) +
        (∑ p : Fin m × Fin m, if p.2 < p.1 then (b₁ p.1 - b₁ p.2) * (b₂ p.1 - b₂ p.2) else 0) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [heq]
      · simp [hgt, not_lt_of_gt hgt]
    rw [hsplit]
    have hA : (∑ p : Fin m × Fin m, if p.1 < p.2 then (b₁ p.1 - b₁ p.2) * (b₂ p.1 - b₂ p.2) else 0) =
        ∑ q : PairIdx m, (b₁ q.1.1 - b₁ q.1.2) * (b₂ q.1.1 - b₂ q.1.2) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro q _; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro _ _; rfl
    have hB : (∑ p : Fin m × Fin m, if p.2 < p.1 then (b₁ p.1 - b₁ p.2) * (b₂ p.1 - b₂ p.2) else 0) =
        ∑ q : PairIdx m, (b₁ q.1.1 - b₁ q.1.2) * (b₂ q.1.1 - b₂ q.1.2) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; have h' := congrArg Subtype.val h
        exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
      · intro q _; exact ⟨(q.1.2, q.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
      · intro _ _; ring
    rw [hA, hB]; ring
  rw [hdouble]
  have hinner : ∀ i : Fin m, ∑ j : Fin m, (b₁ i - b₁ j) * (b₂ i - b₂ j) =
      (m : ℝ) * (b₁ i * b₂ i) + stdDot b₁ b₂ := by
    intro i
    have hterm : ∀ j : Fin m, (b₁ i - b₁ j) * (b₂ i - b₂ j) =
        (b₁ i * b₂ i + b₁ j * b₂ j) - (b₁ i * b₂ j + b₁ j * b₂ i) := fun _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hb₂, mul_zero, ← Finset.sum_mul, hb₁, zero_mul, add_zero, sub_zero]
    rfl
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold stdDot; ring

lemma pairDot_embedV0ToU {m : ℕ} {b₁ b₂ : Fin m → ℝ} (hb₁ : isInV0 b₁) (hb₂ : isInV0 b₂) :
    pairDot (embedV0ToU m b₁) (embedV0ToU m b₂) = ((m : ℝ) - 1) * ((m : ℝ) - 2) * stdDot b₁ b₂ := by
  unfold pairDot
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : PairIdx (m + 1) => p.1.2.val < m)]
  have h1 : (∑ p ∈ Finset.univ.filter (fun p : PairIdx (m + 1) => p.1.2.val < m),
      embedV0ToU m b₁ p * embedV0ToU m b₂ p) =
      ∑ q : PairIdx m, (b₁ q.1.1 + b₁ q.1.2) * (b₂ q.1.1 + b₂ q.1.2) := by
    refine Finset.sum_bij (fun p hp =>
        ⟨(⟨p.1.1.val, lt_trans p.2 (Finset.mem_filter.mp hp).2⟩,
          ⟨p.1.2.val, (Finset.mem_filter.mp hp).2⟩), p.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      apply Subtype.ext; have h' := congrArg Subtype.val h
      exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) h'))
        (Fin.ext (congrArg (fun x => x.2.val) h'))
    · intro q _
      exact ⟨⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2.isLt⟩, rfl⟩
    · intro p hp; simp [embedV0ToU, (Finset.mem_filter.mp hp).2]
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : PairIdx (m + 1) => ¬ p.1.2.val < m),
      embedV0ToU m b₁ p * embedV0ToU m b₂ p) =
      ((m : ℝ) - 2) ^ 2 * stdDot b₁ b₂ := by
    unfold stdDot
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p hp => ⟨p.1.1.val, by have := p.2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have h1' := (Finset.mem_filter.mp hp₁).2
      have h2' := (Finset.mem_filter.mp hp₂).2
      apply Subtype.ext
      exact Prod.ext (Fin.ext (Fin.mk.inj h)) (Fin.ext (by omega))
    · intro i _
      refine ⟨⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
    · intro p hp
      have hnot := (Finset.mem_filter.mp hp).2
      simp only [embedV0ToU, dite_eq_right hnot]; ring
  have hpair := sum_pairIdx_add_mul hb₁ hb₂
  rw [h1, h2]; linarith

lemma pairDot_embedV0ToW {m : ℕ} {b₁ b₂ : Fin m → ℝ} (hb₁ : isInV0 b₁) (hb₂ : isInV0 b₂) :
    pairDot (embedV0ToW m b₁) (embedV0ToW m b₂) = (m : ℝ) * ((m : ℝ) + 1) * stdDot b₁ b₂ := by
  unfold pairDot
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : PairIdx (m + 1) => p.1.2.val < m)]
  have h1 : (∑ p ∈ Finset.univ.filter (fun p : PairIdx (m + 1) => p.1.2.val < m),
      embedV0ToW m b₁ p * embedV0ToW m b₂ p) =
      ∑ q : PairIdx m, (b₁ q.1.1 - b₁ q.1.2) * (b₂ q.1.1 - b₂ q.1.2) := by
    refine Finset.sum_bij (fun p hp =>
        ⟨(⟨p.1.1.val, lt_trans p.2 (Finset.mem_filter.mp hp).2⟩,
          ⟨p.1.2.val, (Finset.mem_filter.mp hp).2⟩), p.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      apply Subtype.ext; have h' := congrArg Subtype.val h
      exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) h'))
        (Fin.ext (congrArg (fun x => x.2.val) h'))
    · intro q _
      exact ⟨⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2.isLt⟩, rfl⟩
    · intro p hp; simp [embedV0ToW, (Finset.mem_filter.mp hp).2]
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : PairIdx (m + 1) => ¬ p.1.2.val < m),
      embedV0ToW m b₁ p * embedV0ToW m b₂ p) =
      (m : ℝ) ^ 2 * stdDot b₁ b₂ := by
    unfold stdDot
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p hp => ⟨p.1.1.val, by have := p.2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have h1' := (Finset.mem_filter.mp hp₁).2
      have h2' := (Finset.mem_filter.mp hp₂).2
      apply Subtype.ext
      exact Prod.ext (Fin.ext (Fin.mk.inj h)) (Fin.ext (by omega))
    · intro i _
      refine ⟨⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
    · intro p hp
      have hnot := (Finset.mem_filter.mp hp).2
      simp only [embedV0ToW, dite_eq_right hnot]; ring
  have hpair := sum_pairIdx_sub_mul hb₁ hb₂
  rw [h1, h2]; linarith

lemma decomp_U {m : ℕ} (hm : 3 ≤ m) {v : PairVec (m + 1)} (hv : isInU v) :
    ∃ (u : PairVec m) (b : Fin m → ℝ), isInU u ∧ isInV0 b ∧
      v = embedPairZero u + embedV0ToU m b := by
  have hm2 : ((m : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let b : Fin m → ℝ := fun i => -v ⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩ / ((m : ℝ) - 2)
  have hb : isInV0 b := by
    unfold isInV0 b
    have hlast := hv (Fin.last m)
    unfold vertexSum at hlast
    rw [Fin.sum_univ_castSucc, pairExt_self, add_zero] at hlast
    have hterm : ∀ i : Fin m, pairExt 1 v (Fin.last m) i.castSucc =
        v ⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩ := by
      intro i; rw [pairExt_gt 1 v (Fin.castSucc_lt_last i), one_mul]
    simp_rw [hterm] at hlast
    simp_rw [neg_div]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, hlast, zero_div, neg_zero]
  let u : PairVec m := fun q =>
    v ⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩ - (b q.1.1 + b q.1.2)
  have hEq : v = embedPairZero u + embedV0ToU m b := by
    funext p
    simp only [Pi.add_apply]
    by_cases h2 : p.1.2.val < m
    · simp only [embedPairZero, embedV0ToU, dite_eq_left h2, u]
      have hsubp : (⟨((⟨p.1.1.val, lt_trans p.2 h2⟩ : Fin m).castSucc,
          (⟨p.1.2.val, h2⟩ : Fin m).castSucc), Fin.castSucc_lt_castSucc_iff.mpr p.2⟩ : PairIdx (m + 1)) = p :=
        Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      rw [hsubp]; ring
    · have hp2 : p.1.2 = Fin.last m := Fin.ext (by have := p.1.2.isLt; simp [Fin.last]; omega)
      have h1 : p.1.1.val < m := by have := p.2; omega
      simp only [embedPairZero, embedV0ToU, dite_eq_right h2, zero_add, b]
      have hsub : (⟨(⟨p.1.1.val, h1⟩ : Fin m).castSucc, Fin.last m⟩ : Fin (m + 1) × Fin (m + 1)) = p.1 :=
        Prod.ext (Fin.ext rfl) hp2.symm
      have hsub' : (⟨((⟨p.1.1.val, h1⟩ : Fin m).castSucc, Fin.last m),
          Fin.castSucc_lt_last ⟨p.1.1.val, h1⟩⟩ : PairIdx (m + 1)) = p :=
        Subtype.ext hsub
      rw [hsub']
      field_simp
  have hu : isInU u := by
    intro i
    have hvi := hv i.castSucc
    have hbi := embedV0ToU_mem_U hb i.castSucc
    have heq := vertexSum_add 1 (embedPairZero u) (embedV0ToU m b) i.castSucc
    rw [← hEq, hvi, hbi, add_zero] at heq
    unfold vertexSum at heq ⊢
    rw [Fin.sum_univ_castSucc] at heq
    simp only [pairExt_embedPairZero, Fin.val_castSucc, Fin.isLt, dite_eq_left, Fin.val_last,
      lt_irrefl, dite_false, add_zero] at heq
    exact heq.symm
  exact ⟨u, b, hu, hb, hEq⟩

lemma decomp_W {m : ℕ} (hm : 2 ≤ m) {v : PairVec (m + 1)} (hv : isInW v) :
    ∃ (u : PairVec m) (b : Fin m → ℝ), isInW u ∧ isInV0 b ∧
      v = embedPairZero u + embedV0ToW m b := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  let b : Fin m → ℝ := fun i => -v ⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩ / (m : ℝ)
  have hb : isInV0 b := by
    unfold isInV0 b
    have hlast := hv (Fin.last m)
    unfold vertexSum at hlast
    rw [Fin.sum_univ_castSucc, pairExt_self, add_zero] at hlast
    have hterm : ∀ i : Fin m, pairExt (-1) v (Fin.last m) i.castSucc =
        -v ⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩ := by
      intro i; rw [pairExt_gt (-1) v (Fin.castSucc_lt_last i)]; ring
    simp_rw [hterm] at hlast
    simp_rw [← Finset.sum_div, hlast, zero_div]
  let u : PairVec m := fun q =>
    v ⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩ - (b q.1.1 - b q.1.2)
  have hEq : v = embedPairZero u + embedV0ToW m b := by
    funext p
    simp only [Pi.add_apply]
    by_cases h2 : p.1.2.val < m
    · simp only [embedPairZero, embedV0ToW, dite_eq_left h2, u]
      have hsubp : (⟨((⟨p.1.1.val, lt_trans p.2 h2⟩ : Fin m).castSucc,
          (⟨p.1.2.val, h2⟩ : Fin m).castSucc), Fin.castSucc_lt_castSucc_iff.mpr p.2⟩ : PairIdx (m + 1)) = p :=
        Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      rw [hsubp]; ring
    · have hp2 : p.1.2 = Fin.last m := Fin.ext (by have := p.1.2.isLt; simp [Fin.last]; omega)
      have h1 : p.1.1.val < m := by have := p.2; omega
      simp only [embedPairZero, embedV0ToW, dite_eq_right h2, zero_add, b]
      have hsub' : (⟨((⟨p.1.1.val, h1⟩ : Fin m).castSucc, Fin.last m),
          Fin.castSucc_lt_last ⟨p.1.1.val, h1⟩⟩ : PairIdx (m + 1)) = p :=
        Subtype.ext (Prod.ext (Fin.ext rfl) hp2.symm)
      rw [hsub']
      field_simp
  have hu : isInW u := by
    intro i
    have hvi := hv i.castSucc
    have hbi := embedV0ToW_mem_W hb i.castSucc
    have heq := vertexSum_add (-1) (embedPairZero u) (embedV0ToW m b) i.castSucc
    rw [← hEq, hvi, hbi, add_zero] at heq
    unfold vertexSum at heq ⊢
    rw [Fin.sum_univ_castSucc] at heq
    simp only [pairExt_embedPairZero, Fin.val_castSucc, Fin.isLt, dite_eq_left, Fin.val_last,
      lt_irrefl, dite_false, add_zero] at heq
    exact heq.symm
  exact ⟨u, b, hu, hb, hEq⟩

/-! ### Explicit Action of `tElem` on `wVec`, `gVec`, `embedV0ToU`, `embedV0ToW` -/

lemma tElem_U_wVec (m : ℕ) (hm : 4 ≤ m) :
    evalRep (rhoPair (m + 1) 1 (by norm_num)) (tElem ℝ m) (embedPairZero (wVec m)) =
      (((m : ℝ) - 1) * ((m : ℝ) - 3) / ((m : ℝ) - 2)) • wVec (m + 1) := by
  funext p
  rw [tElem_rhoPair_apply (by norm_num)]
  simp only [Pi.smul_apply, smul_eq_mul, wVec_apply (show 3 ≤ m + 1 by omega), Nat.cast_add,
    Nat.cast_one]
  set i := p.1.1.val
  set j := p.1.2.val
  have hij : i < j := p.2
  have hjle : j ≤ m := by omega
  have hlast1 : embedPairZero (wVec m) ⟨(⟨j - 1, by omega⟩, Fin.last m), by show j - 1 < m; omega⟩ = 0 := by
    simp [embedPairZero]
  have hlast2 : embedPairZero (wVec m) ⟨(⟨i, by omega⟩, Fin.last m), by show i < m; omega⟩ = 0 := by
    simp [embedPairZero]
  rw [hlast1, hlast2, mul_zero, add_zero, add_zero]
  have hm2 : (m : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm1 : (m : ℝ) + 1 - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hjle]
  have hji1 : ((j - i - 1 : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) - 1 := by
    have h1 : i + 1 ≤ j := by omega
    have h2 : j - i - 1 = j - (i + 1) := by omega
    rw [h2, Nat.cast_sub h1]; push_cast; ring
  have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hmj, hji1]
  have hA : (i : ℝ) * (if h : 0 < i then embedPairZero (wVec m) ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩),
      by show i - 1 < j - 1; omega⟩ else 0) =
      (i : ℝ) * ((((j : ℝ) - 1) - ((i : ℝ) - 1)) -
        (((((i : ℝ) - 1) ^ 2 - ((m : ℝ) - 1) * ((i : ℝ) - 1) + (m : ℝ) * ((m : ℝ) - 1) / 2) +
          (((j : ℝ) - 1) ^ 2 - ((m : ℝ) - 1) * ((j : ℝ) - 1) + (m : ℝ) * ((m : ℝ) - 1) / 2)) /
          ((m : ℝ) - 2)) + (m : ℝ) * ((m : ℝ) + 1) / (3 * ((m : ℝ) - 2))) := by
    by_cases hi0 : 0 < i
    · have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi0]; simp
      have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hi0, embedPairZero, dite_eq_left hjm, wVec_apply (by omega : 3 ≤ m), hi1, hj1]
    · have hi0' : i = 0 := by omega
      simp [hi0']
  have hB : ((j : ℝ) - (i : ℝ) - 1) * (if h : i + 1 < j then
      embedPairZero (wVec m) ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), by show i < j - 1; omega⟩ else 0) =
      ((j : ℝ) - (i : ℝ) - 1) * ((((j : ℝ) - 1) - (i : ℝ)) -
        ((((i : ℝ) ^ 2 - ((m : ℝ) - 1) * (i : ℝ) + (m : ℝ) * ((m : ℝ) - 1) / 2) +
          (((j : ℝ) - 1) ^ 2 - ((m : ℝ) - 1) * ((j : ℝ) - 1) + (m : ℝ) * ((m : ℝ) - 1) / 2)) /
          ((m : ℝ) - 2)) + (m : ℝ) * ((m : ℝ) + 1) / (3 * ((m : ℝ) - 2))) := by
    by_cases hgap : i + 1 < j
    · have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hgap, embedPairZero, dite_eq_left hjm, wVec_apply (by omega : 3 ≤ m), hj1]
    · have hjeq : j = i + 1 := by omega
      simp only [hjeq, Nat.cast_add, Nat.cast_one]; ring
  have hC : ((m : ℝ) - (j : ℝ)) * (if h : j < m then
      embedPairZero (wVec m) ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij⟩ else 0) =
      ((m : ℝ) - (j : ℝ)) * (((j : ℝ) - (i : ℝ)) -
        ((((i : ℝ) ^ 2 - ((m : ℝ) - 1) * (i : ℝ) + (m : ℝ) * ((m : ℝ) - 1) / 2) +
          ((j : ℝ) ^ 2 - ((m : ℝ) - 1) * (j : ℝ) + (m : ℝ) * ((m : ℝ) - 1) / 2)) /
          ((m : ℝ) - 2)) + (m : ℝ) * ((m : ℝ) + 1) / (3 * ((m : ℝ) - 2))) := by
    by_cases hjm : j < m
    · simp only [embedPairZero, dite_eq_left hjm, wVec_apply (by omega : 3 ≤ m)]
    · have hjeq : j = m := by omega
      simp only [hjeq]; ring
  rw [hA, hB, hC]
  change _ = (((m : ℝ) - 1) * ((m : ℝ) - 3) / ((m : ℝ) - 2)) *
    (((j : ℝ) - (i : ℝ)) -
      ((((i : ℝ) ^ 2 - ((m : ℝ) + 1 - 1) * (i : ℝ) + ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2) +
        ((j : ℝ) ^ 2 - ((m : ℝ) + 1 - 1) * (j : ℝ) + ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2)) /
        ((m : ℝ) + 1 - 2)) +
      ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) / (3 * ((m : ℝ) + 1 - 2)))
  field_simp [hm2, hm1]
  ring

lemma tElem_U_q1 (m : ℕ) (_hm : 3 ≤ m) :
    evalRep (rhoPair (m + 1) 1 (by norm_num)) (tElem ℝ m) (embedV0ToU m (q1Vec m)) = 0 := by
  funext p
  rw [tElem_rhoPair_apply (by norm_num)]
  simp only [Pi.zero_apply, one_mul]
  set i := p.1.1.val
  set j := p.1.2.val
  have hij : i < j := p.2
  have hjle : j ≤ m := by omega
  have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hjle]
  have hji1 : ((j - i - 1 : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) - 1 := by
    have h1 : i + 1 ≤ j := by omega
    have h2 : j - i - 1 = j - (i + 1) := by omega
    rw [h2, Nat.cast_sub h1]; push_cast; ring
  have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hmj, hji1]
  have hA : (i : ℝ) * (if h : 0 < i then embedV0ToU m (q1Vec m) ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩),
      by show i - 1 < j - 1; omega⟩ else 0) =
      (i : ℝ) * ((2 * ((i : ℝ) - 1) - ((m : ℝ) - 1)) + (2 * ((j : ℝ) - 1) - ((m : ℝ) - 1))) := by
    by_cases hi0 : 0 < i
    · have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi0]; simp
      have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hi0, embedV0ToU, dite_eq_left hjm, q1Vec, hi1, hj1]
    · have hi0' : i = 0 := by omega
      simp [hi0']
  have hB : ((j : ℝ) - (i : ℝ) - 1) * (if h : i + 1 < j then
      embedV0ToU m (q1Vec m) ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), by show i < j - 1; omega⟩ else 0) =
      ((j : ℝ) - (i : ℝ) - 1) * ((2 * (i : ℝ) - ((m : ℝ) - 1)) + (2 * ((j : ℝ) - 1) - ((m : ℝ) - 1))) := by
    by_cases hgap : i + 1 < j
    · have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hgap, embedV0ToU, dite_eq_left hjm, q1Vec, hj1]
    · have hjeq : j = i + 1 := by omega
      simp only [hjeq, Nat.cast_add, Nat.cast_one]; ring
  have hC : ((m : ℝ) - (j : ℝ)) * (if h : j < m then
      embedV0ToU m (q1Vec m) ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij⟩ else 0) =
      ((m : ℝ) - (j : ℝ)) * ((2 * (i : ℝ) - ((m : ℝ) - 1)) + (2 * (j : ℝ) - ((m : ℝ) - 1))) := by
    by_cases hjm : j < m
    · simp only [embedV0ToU, dite_eq_left hjm, q1Vec]
    · have hjeq : j = m := by omega
      simp only [hjeq]; ring
  have hL1 : embedV0ToU m (q1Vec m) ⟨(⟨j - 1, by omega⟩, Fin.last m), by show j - 1 < m; omega⟩ =
      -((m : ℝ) - 2) * (2 * ((j : ℝ) - 1) - ((m : ℝ) - 1)) := by
    simp only [embedV0ToU, Fin.val_last, lt_irrefl, dite_false, q1Vec, hj1]
  have hL2 : embedV0ToU m (q1Vec m) ⟨(⟨i, by omega⟩, Fin.last m), by show i < m; omega⟩ =
      -((m : ℝ) - 2) * (2 * (i : ℝ) - ((m : ℝ) - 1)) := by
    simp only [embedV0ToU, Fin.val_last, lt_irrefl, dite_false, q1Vec]
  rw [hA, hB, hC, hL1, hL2]
  ring

lemma tElem_U_q2 (m : ℕ) (hm : 3 ≤ m) :
    evalRep (rhoPair (m + 1) 1 (by norm_num)) (tElem ℝ m) (embedV0ToU m (q2Vec m)) =
      (12 * ((m : ℝ) - 1)) • wVec (m + 1) := by
  funext p
  rw [tElem_rhoPair_apply (by norm_num)]
  simp only [Pi.smul_apply, smul_eq_mul, one_mul, wVec_apply (show 3 ≤ m + 1 by omega),
    Nat.cast_add, Nat.cast_one]
  set i := p.1.1.val
  set j := p.1.2.val
  have hij : i < j := p.2
  have hjle : j ≤ m := by omega
  have hm1 : (m : ℝ) + 1 - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hjle]
  have hji1 : ((j - i - 1 : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) - 1 := by
    have h1 : i + 1 ≤ j := by omega
    have h2 : j - i - 1 = j - (i + 1) := by omega
    rw [h2, Nat.cast_sub h1]; push_cast; ring
  have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hmj, hji1]
  have hA : (i : ℝ) * (if h : 0 < i then embedV0ToU m (q2Vec m) ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩),
      by show i - 1 < j - 1; omega⟩ else 0) =
      (i : ℝ) * ((3 * (2 * ((i : ℝ) - 1) - ((m : ℝ) - 1)) ^ 2 - ((m : ℝ) ^ 2 - 1)) +
        (3 * (2 * ((j : ℝ) - 1) - ((m : ℝ) - 1)) ^ 2 - ((m : ℝ) ^ 2 - 1))) := by
    by_cases hi0 : 0 < i
    · have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi0]; simp
      have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hi0, embedV0ToU, dite_eq_left hjm, q2Vec, hi1, hj1]
    · have hi0' : i = 0 := by omega
      simp [hi0']
  have hB : ((j : ℝ) - (i : ℝ) - 1) * (if h : i + 1 < j then
      embedV0ToU m (q2Vec m) ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), by show i < j - 1; omega⟩ else 0) =
      ((j : ℝ) - (i : ℝ) - 1) * ((3 * (2 * (i : ℝ) - ((m : ℝ) - 1)) ^ 2 - ((m : ℝ) ^ 2 - 1)) +
        (3 * (2 * ((j : ℝ) - 1) - ((m : ℝ) - 1)) ^ 2 - ((m : ℝ) ^ 2 - 1))) := by
    by_cases hgap : i + 1 < j
    · have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hgap, embedV0ToU, dite_eq_left hjm, q2Vec, hj1]
    · have hjeq : j = i + 1 := by omega
      simp only [hjeq, Nat.cast_add, Nat.cast_one]; ring
  have hC : ((m : ℝ) - (j : ℝ)) * (if h : j < m then
      embedV0ToU m (q2Vec m) ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij⟩ else 0) =
      ((m : ℝ) - (j : ℝ)) * ((3 * (2 * (i : ℝ) - ((m : ℝ) - 1)) ^ 2 - ((m : ℝ) ^ 2 - 1)) +
        (3 * (2 * (j : ℝ) - ((m : ℝ) - 1)) ^ 2 - ((m : ℝ) ^ 2 - 1))) := by
    by_cases hjm : j < m
    · simp only [embedV0ToU, dite_eq_left hjm, q2Vec]
    · have hjeq : j = m := by omega
      simp only [hjeq]; ring
  have hL1 : embedV0ToU m (q2Vec m) ⟨(⟨j - 1, by omega⟩, Fin.last m), by show j - 1 < m; omega⟩ =
      -((m : ℝ) - 2) * (3 * (2 * ((j : ℝ) - 1) - ((m : ℝ) - 1)) ^ 2 - ((m : ℝ) ^ 2 - 1)) := by
    simp only [embedV0ToU, Fin.val_last, lt_irrefl, dite_false, q2Vec, hj1]
  have hL2 : embedV0ToU m (q2Vec m) ⟨(⟨i, by omega⟩, Fin.last m), by show i < m; omega⟩ =
      -((m : ℝ) - 2) * (3 * (2 * (i : ℝ) - ((m : ℝ) - 1)) ^ 2 - ((m : ℝ) ^ 2 - 1)) := by
    simp only [embedV0ToU, Fin.val_last, lt_irrefl, dite_false, q2Vec]
  rw [hA, hB, hC, hL1, hL2]
  change _ = (12 * ((m : ℝ) - 1)) *
    (((j : ℝ) - (i : ℝ)) -
      ((((i : ℝ) ^ 2 - ((m : ℝ) + 1 - 1) * (i : ℝ) + ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2) +
        ((j : ℝ) ^ 2 - ((m : ℝ) + 1 - 1) * (j : ℝ) + ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2)) /
        ((m : ℝ) + 1 - 2)) +
      ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) / (3 * ((m : ℝ) + 1 - 2)))
  field_simp [hm1]
  ring

lemma tElem_W_gVec (m : ℕ) (hm : 3 ≤ m) :
    evalRep (rhoPair (m + 1) (-1) (by norm_num)) (tElem ℝ m) (embedPairZero (gVec m)) =
      (((m : ℝ) + 1) * ((m : ℝ) - 2) / (m : ℝ)) • gVec (m + 1) := by
  funext p
  rw [tElem_rhoPair_apply (by norm_num)]
  simp only [Pi.smul_apply, smul_eq_mul, gVec_apply (show 1 ≤ m + 1 by omega), Nat.cast_add,
    Nat.cast_one]
  set i := p.1.1.val
  set j := p.1.2.val
  have hij : i < j := p.2
  have hjle : j ≤ m := by omega
  have hlast1 : embedPairZero (gVec m) ⟨(⟨j - 1, by omega⟩, Fin.last m), by show j - 1 < m; omega⟩ = 0 := by
    simp [embedPairZero]
  have hlast2 : embedPairZero (gVec m) ⟨(⟨i, by omega⟩, Fin.last m), by show i < m; omega⟩ = 0 := by
    simp [embedPairZero]
  rw [hlast1, hlast2, mul_zero, add_zero, add_zero]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hjle]
  have hji1 : ((j - i - 1 : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) - 1 := by
    have h1 : i + 1 ≤ j := by omega
    have h2 : j - i - 1 = j - (i + 1) := by omega
    rw [h2, Nat.cast_sub h1]; push_cast; ring
  have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hmj, hji1]
  have hA : (i : ℝ) * (if h : 0 < i then embedPairZero (gVec m) ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩),
      by show i - 1 < j - 1; omega⟩ else 0) =
      (i : ℝ) * (1 - 2 * (((j : ℝ) - 1) - ((i : ℝ) - 1)) / (m : ℝ)) := by
    by_cases hi0 : 0 < i
    · have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi0]; simp
      have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hi0, embedPairZero, dite_eq_left hjm, gVec_apply (by omega : 1 ≤ m), hi1, hj1]
    · have hi0' : i = 0 := by omega
      simp [hi0']
  have hB : ((j : ℝ) - (i : ℝ) - 1) * (if h : i + 1 < j then
      embedPairZero (gVec m) ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), by show i < j - 1; omega⟩ else 0) =
      ((j : ℝ) - (i : ℝ) - 1) * (1 - 2 * (((j : ℝ) - 1) - (i : ℝ)) / (m : ℝ)) := by
    by_cases hgap : i + 1 < j
    · have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hgap, embedPairZero, dite_eq_left hjm, gVec_apply (by omega : 1 ≤ m), hj1]
    · have hjeq : j = i + 1 := by omega
      simp only [hjeq, Nat.cast_add, Nat.cast_one]; ring
  have hC : ((m : ℝ) - (j : ℝ)) * (if h : j < m then
      embedPairZero (gVec m) ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij⟩ else 0) =
      ((m : ℝ) - (j : ℝ)) * (1 - 2 * ((j : ℝ) - (i : ℝ)) / (m : ℝ)) := by
    by_cases hjm : j < m
    · simp only [embedPairZero, dite_eq_left hjm, gVec_apply (by omega : 1 ≤ m)]
    · have hjeq : j = m := by omega
      simp only [hjeq]; ring
  rw [hA, hB, hC]
  field_simp [hm0, hm1]
  ring

lemma tElem_W_q1 (m : ℕ) (hm : 2 ≤ m) :
    evalRep (rhoPair (m + 1) (-1) (by norm_num)) (tElem ℝ m) (embedV0ToW m (q1Vec m)) =
      (-2 * ((m : ℝ) + 1)) • gVec (m + 1) := by
  funext p
  rw [tElem_rhoPair_apply (by norm_num)]
  simp only [Pi.smul_apply, smul_eq_mul, gVec_apply (show 1 ≤ m + 1 by omega), Nat.cast_add,
    Nat.cast_one]
  set i := p.1.1.val
  set j := p.1.2.val
  have hij : i < j := p.2
  have hjle : j ≤ m := by omega
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hjle]
  have hji1 : ((j - i - 1 : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) - 1 := by
    have h1 : i + 1 ≤ j := by omega
    have h2 : j - i - 1 = j - (i + 1) := by omega
    rw [h2, Nat.cast_sub h1]; push_cast; ring
  have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hmj, hji1]
  have hA : (i : ℝ) * (if h : 0 < i then embedV0ToW m (q1Vec m) ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩),
      by show i - 1 < j - 1; omega⟩ else 0) =
      (i : ℝ) * ((2 * ((i : ℝ) - 1) - ((m : ℝ) - 1)) - (2 * ((j : ℝ) - 1) - ((m : ℝ) - 1))) := by
    by_cases hi0 : 0 < i
    · have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi0]; simp
      have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hi0, embedV0ToW, dite_eq_left hjm, q1Vec, hi1, hj1]
    · have hi0' : i = 0 := by omega
      simp [hi0']
  have hB : ((j : ℝ) - (i : ℝ) - 1) * (if h : i + 1 < j then
      embedV0ToW m (q1Vec m) ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), by show i < j - 1; omega⟩ else 0) =
      ((j : ℝ) - (i : ℝ) - 1) * ((2 * (i : ℝ) - ((m : ℝ) - 1)) - (2 * ((j : ℝ) - 1) - ((m : ℝ) - 1))) := by
    by_cases hgap : i + 1 < j
    · have hjm : j - 1 < m := by omega
      simp only [dite_eq_left hgap, embedV0ToW, dite_eq_left hjm, q1Vec, hj1]
    · have hjeq : j = i + 1 := by omega
      simp only [hjeq, Nat.cast_add, Nat.cast_one]; ring
  have hC : ((m : ℝ) - (j : ℝ)) * (if h : j < m then
      embedV0ToW m (q1Vec m) ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij⟩ else 0) =
      ((m : ℝ) - (j : ℝ)) * ((2 * (i : ℝ) - ((m : ℝ) - 1)) - (2 * (j : ℝ) - ((m : ℝ) - 1))) := by
    by_cases hjm : j < m
    · simp only [embedV0ToW, dite_eq_left hjm, q1Vec]
    · have hjeq : j = m := by omega
      simp only [hjeq]; ring
  have hL1 : embedV0ToW m (q1Vec m) ⟨(⟨j - 1, by omega⟩, Fin.last m), by show j - 1 < m; omega⟩ =
      -(m : ℝ) * (2 * ((j : ℝ) - 1) - ((m : ℝ) - 1)) := by
    simp only [embedV0ToW, Fin.val_last, lt_irrefl, dite_false, q1Vec, hj1]
  have hL2 : embedV0ToW m (q1Vec m) ⟨(⟨i, by omega⟩, Fin.last m), by show i < m; omega⟩ =
      -(m : ℝ) * (2 * (i : ℝ) - ((m : ℝ) - 1)) := by
    simp only [embedV0ToW, Fin.val_last, lt_irrefl, dite_false, q1Vec]
  rw [hA, hB, hC, hL1, hL2]
  field_simp [hm1]
  ring

/-! ### Main Hook Eigenspace Simplicity Theorems on `U_n` and `W_n` -/

lemma isInU_three_eq_zero {u : PairVec 3} (hu : isInU u) : u = 0 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  unfold vertexSum at h0 h1 h2
  simp [Fin.sum_univ_three, pairExt_lt, pairExt_gt, pairExt_self] at h0 h1 h2
  funext p
  rcases p with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> simp at hab <;> simp <;> linarith

lemma isInW_two_eq_zero {u : PairVec 2} (hu : isInW u) : u = 0 := by
  have h0 := hu 0
  unfold vertexSum at h0
  simp [Fin.sum_univ_two, pairExt_lt, pairExt_self] at h0
  funext p
  rcases p with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> simp at hab
  simp [h0]

lemma evalRep_preserves_U {n : ℕ} (a : MonoidAlgebra ℝ (Equiv.Perm (Fin n)))
    {v : PairVec n} (hv : isInU v) :
    isInU (evalRep (rhoPair n 1 (by norm_num)) a v) := by
  intro i
  unfold vertexSum
  simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply]
  have hlin : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → PairVec n),
      ∑ j : Fin n, pairExt 1 (∑ w ∈ s, f w) i j = ∑ w ∈ s, vertexSum 1 (f w) i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [pairExt]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha, pairExt_add, Finset.sum_add_distrib, ih]
      rfl
  rw [hlin]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [vertexSum_smul, rhoPair_preserves_U w hv i, mul_zero]

lemma evalRep_preserves_W {n : ℕ} (a : MonoidAlgebra ℝ (Equiv.Perm (Fin n)))
    {v : PairVec n} (hv : isInW v) :
    isInW (evalRep (rhoPair n (-1) (by norm_num)) a v) := by
  intro i
  unfold vertexSum
  simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply]
  have hlin : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → PairVec n),
      ∑ j : Fin n, pairExt (-1) (∑ w ∈ s, f w) i j = ∑ w ∈ s, vertexSum (-1) (f w) i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [pairExt]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha, pairExt_add, Finset.sum_add_distrib, ih]
      rfl
  rw [hlin]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [vertexSum_smul, rhoPair_preserves_W w hv i, mul_zero]

lemma hook_U_eig_wVec_four_gen (m : ℕ) (hm : m = 3) (k : ℕ) (hk : k ≤ m + 1) :
    evalRep (rhoPair (m + 1) 1 (by norm_num)) (R_hook ℝ (m + 1) k) (wVec (m + 1)) =
      (muU (m + 1) k : ℝ) • wVec (m + 1) := by
  cases k with
  | zero => rw [R_hook_zero, evalRep_rhoPair_one]; simp [muU]
  | succ j =>
    have hint := congrArg (fun a => evalRep (rhoPair (m + 1) 1 (by norm_num)) a (embedV0ToU m (q2Vec m)))
      (hook_intertwine_tn ℝ m (j + 1) (by omega) hk)
    simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
      LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoPair_one, Nat.add_sub_cancel] at hint
    rw [tElem_U_q2 m (by omega), map_smul, embedAlg_rhoPair_embedV0ToU,
      embedAlg_rhoPair_embedV0ToU] at hint
    have hR_zero_aux : ∀ r : ℕ, 1 ≤ r → evalRep (rhoStd m) (R_hook ℝ m r) (q2Vec m) = 0 := by
      cases hm
      intro r hr
      have hq12 : stdDot (q2Vec 3) (q1Vec 3) = 0 := by
        simp [stdDot, Fin.sum_univ_three, q1Vec, q2Vec]
        norm_num
      exact R_hook_V0_three_orth_q1_eq_zero r hr _ (q2Vec_mem_V0 3) hq12
    rw [hR_zero_aux (j + 1) (by omega)] at hint
    have h0U : embedV0ToU m (0 : Fin m → ℝ) = 0 := by funext p; simp [embedV0ToU]
    rw [h0U, zero_add] at hint
    have hR0V0 : isInV0 (evalRep (rhoStd m) (R_hook ℝ m j) (q2Vec m)) := by
      unfold isInV0
      simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [← Finset.mul_sum, rhoStd_preserves_V0 w (q2Vec_mem_V0 m), mul_zero]
    rw [jmElem_rhoPair_embedV0ToU hR0V0, add_zero] at hint
    have hc24 : (12 * ((m : ℝ) - 1)) ≠ 0 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
      linarith
    cases j with
    | zero =>
      rw [R_hook_zero, evalRep_rhoStd_one, map_smul, tElem_U_q2 m (by omega)] at hint
      apply smul_right_injective _ hc24
      dsimp only
      rw [hint, smul_smul, smul_smul]
      congr 1
      subst hm; simp [muU]; norm_num
    | succ j' =>
      rw [hR_zero_aux (j' + 1) (by omega), h0U, smul_zero, map_zero] at hint
      apply smul_right_injective _ hc24
      dsimp only
      rw [hint, smul_smul]
      have hmu0 : muU (m + 1) (j' + 2) = 0 := by
        subst hm; unfold muU; simp [Nat.choose_eq_zero_of_lt (by omega : 0 < j' + 2),
          Nat.choose_eq_zero_of_lt (by omega : 0 < j' + 1)]
      simp [hmu0]

/-- Exact eigenvalue of `R_hook ℝ n k` on `wVec n ∈ U_n` for all `n ≥ 4`. -/
theorem hook_U_eig_wVec (n : ℕ) (hn : 4 ≤ n) :
    ∀ k ≤ n, evalRep (rhoPair n 1 (by norm_num)) (R_hook ℝ n k) (wVec n) = (muU n k : ℝ) • wVec n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hgen : ∀ r : ℕ, r = 3 + 1 → ∀ k ≤ r,
        evalRep (rhoPair r 1 (by norm_num)) (R_hook ℝ r k) (wVec r) = (muU r k : ℝ) • wVec r := by
      rintro _ rfl
      exact hook_U_eig_wVec_four_gen 3 rfl
    exact hgen 4 rfl
  | succ m hm ih =>
    intro k hk
    cases k with
    | zero => rw [R_hook_zero, evalRep_rhoPair_one]; simp [muU]
    | succ j =>
      have hint := congrArg (fun a => evalRep (rhoPair (m + 1) 1 (by norm_num)) a (embedPairZero (wVec m)))
        (hook_intertwine_tn ℝ m (j + 1) (by omega) hk)
      simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
        LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoPair_one, Nat.add_sub_cancel] at hint
      rw [tElem_U_wVec m hm, map_smul, embedAlg_rhoPair_embedPairZero,
        embedAlg_rhoPair_embedPairZero] at hint
      have hw1 : evalRep (rhoPair m 1 (by norm_num)) (R_hook ℝ m (j + 1)) (wVec m) =
          (muU m (j + 1) : ℝ) • wVec m := by
        by_cases hj : j + 1 ≤ m
        · exact ih (j + 1) hj
        · have h0 : R_hook ℝ m (j + 1) = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hj]; simp
          have hmu0 : muU m (j + 1) = 0 := by
            unfold muU; simp [Nat.choose_eq_zero_of_lt (by omega : m - 4 < j + 1),
              Nat.choose_eq_zero_of_lt (by omega : m - 4 < j)]
          rw [h0, evalRep_zero, hmu0]; simp
      have hw0 := ih j (by omega)
      rw [hw1, hw0] at hint
      have he1 : embedPairZero ((muU m (j + 1) : ℝ) • wVec m) =
          (muU m (j + 1) : ℝ) • embedPairZero (wVec m) := by
        funext p; by_cases h : p.1.2.val < m <;> simp [embedPairZero, h]
      have he0 : embedPairZero ((muU m j : ℝ) • wVec m) =
          (muU m j : ℝ) • embedPairZero (wVec m) := by
        funext p; by_cases h : p.1.2.val < m <;> simp [embedPairZero, h]
      have hwU : isInU (wVec m) := projU_mem_U (by omega) (dVec m)
      rw [he1, he0, map_smul, jmElem_rhoPair_embedPairZero (by norm_num) hwU] at hint
      simp only [smul_smul, ← add_smul, map_smul, tElem_U_wVec m hm] at hint
      have hcm : (((m : ℝ) - 1) * ((m : ℝ) - 3) / ((m : ℝ) - 2)) ≠ 0 := by
        have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
        have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (m : ℝ) - 3 ≠ 0 := by linarith
        have h3 : (m : ℝ) - 2 ≠ 0 := by linarith
        positivity
      apply smul_right_injective _ hcm
      dsimp only
      rw [hint, smul_smul]
      congr 1
      have hrec := muU_rec m (j + 1) hm (by omega) hk
      simp only [Nat.add_sub_cancel] at hrec
      have hcoeff : ((m + 2 - (j + 1) : ℕ) : ℝ) + ((m : ℝ) - 2) = ((2 * (m : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hrec, ← hcoeff]
      ring

/-- Exact eigenvalue of `R_hook ℝ n k` on `gVec n ∈ W_n` for all `n ≥ 3`. -/
theorem hook_W_eig_gVec (n : ℕ) (hn : 3 ≤ n) :
    ∀ k ≤ n, evalRep (rhoPair n (-1) (by norm_num)) (R_hook ℝ n k) (gVec n) = (muW n k : ℝ) • gVec n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro k hk
    cases k with
    | zero => rw [R_hook_zero, evalRep_rhoPair_one]; simp [muW]
    | succ j =>
      change evalRep (rhoPair (2 + 1) (-1) (by norm_num)) (R_hook ℝ (2 + 1) (j + 1)) (gVec (2 + 1)) =
        (muW (2 + 1) (j + 1) : ℝ) • gVec (2 + 1)
      have hint := congrArg (fun a => evalRep (rhoPair (2 + 1) (-1) (by norm_num)) a (embedV0ToW 2 (q1Vec 2)))
        (hook_intertwine_tn ℝ 2 (j + 1) (by omega) hk)
      simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
        LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoPair_one, Nat.add_sub_cancel] at hint
      rw [tElem_W_q1 2 (by omega), map_smul, embedAlg_rhoPair_embedV0ToW,
        embedAlg_rhoPair_embedV0ToW] at hint
      have hR1 : evalRep (rhoStd 2) (R_hook ℝ 2 (j + 1)) (q1Vec 2) = 0 :=
        R_hook_V0_two_eq_zero (j + 1) (by omega) _ (q1Vec_mem_V0 2)
      rw [hR1] at hint
      have h0W : embedV0ToW 2 (0 : Fin 2 → ℝ) = 0 := by funext p; simp [embedV0ToW]
      rw [h0W, zero_add] at hint
      have hR0V0 : isInV0 (evalRep (rhoStd 2) (R_hook ℝ 2 j) (q1Vec 2)) := by
        unfold isInV0
        simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [← Finset.mul_sum, rhoStd_preserves_V0 w (q1Vec_mem_V0 2), mul_zero]
      rw [jmElem_rhoPair_embedV0ToW hR0V0] at hint
      have hc6 : (-2 * (((2 : ℕ) : ℝ) + 1)) ≠ 0 := by norm_num
      cases j with
      | zero =>
        rw [R_hook_zero, evalRep_rhoStd_one, ← add_smul, map_smul, tElem_W_q1 2 (by omega)] at hint
        apply smul_right_injective _ hc6
        dsimp only
        rw [hint, smul_smul, smul_smul]
        congr 1; simp [muW]; norm_num
      | succ j' =>
        have hR0 : evalRep (rhoStd 2) (R_hook ℝ 2 (j' + 1)) (q1Vec 2) = 0 :=
          R_hook_V0_two_eq_zero (j' + 1) (by omega) _ (q1Vec_mem_V0 2)
        rw [hR0, h0W, smul_zero, smul_zero, add_zero, map_zero] at hint
        apply smul_right_injective _ hc6
        dsimp only
        rw [hint, smul_smul]
        have hmu0 : muW 3 (j' + 2) = 0 := by
          unfold muW; simp [Nat.choose_eq_zero_of_lt (by omega : 0 < j' + 2),
            Nat.choose_eq_zero_of_lt (by omega : 0 < j' + 1)]
        simp [hmu0]
  | succ m hm ih =>
    intro k hk
    cases k with
    | zero => rw [R_hook_zero, evalRep_rhoPair_one]; simp [muW]
    | succ j =>
      have hint := congrArg (fun a => evalRep (rhoPair (m + 1) (-1) (by norm_num)) a (embedPairZero (gVec m)))
        (hook_intertwine_tn ℝ m (j + 1) (by omega) hk)
      simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
        LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoPair_one, Nat.add_sub_cancel] at hint
      rw [tElem_W_gVec m hm, map_smul, embedAlg_rhoPair_embedPairZero,
        embedAlg_rhoPair_embedPairZero] at hint
      have hg1 : evalRep (rhoPair m (-1) (by norm_num)) (R_hook ℝ m (j + 1)) (gVec m) =
          (muW m (j + 1) : ℝ) • gVec m := by
        by_cases hj : j + 1 ≤ m
        · exact ih (j + 1) hj
        · have h0 : R_hook ℝ m (j + 1) = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hj]; simp
          have hmu0 : muW m (j + 1) = 0 := by
            unfold muW; simp [Nat.choose_eq_zero_of_lt (by omega : m - 3 < j + 1),
              Nat.choose_eq_zero_of_lt (by omega : m - 3 < j)]
          rw [h0, evalRep_zero, hmu0]; simp
      have hg0 := ih j (by omega)
      rw [hg1, hg0] at hint
      have he1 : embedPairZero ((muW m (j + 1) : ℝ) • gVec m) =
          (muW m (j + 1) : ℝ) • embedPairZero (gVec m) := by
        funext p; by_cases h : p.1.2.val < m <;> simp [embedPairZero, h]
      have he0 : embedPairZero ((muW m j : ℝ) • gVec m) =
          (muW m j : ℝ) • embedPairZero (gVec m) := by
        funext p; by_cases h : p.1.2.val < m <;> simp [embedPairZero, h]
      have hgW : isInW (gVec m) := projW_mem_W (by omega) (fVec m)
      rw [he1, he0, map_smul, jmElem_rhoPair_embedPairZero (by norm_num) hgW] at hint
      simp only [smul_smul, ← add_smul, map_smul, tElem_W_gVec m hm] at hint
      have hcm : (((m : ℝ) + 1) * ((m : ℝ) - 2) / (m : ℝ)) ≠ 0 := by
        have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
        have h1 : (m : ℝ) + 1 ≠ 0 := by linarith
        have h2 : (m : ℝ) - 2 ≠ 0 := by linarith
        have h3 : (m : ℝ) ≠ 0 := by linarith
        positivity
      apply smul_right_injective _ hcm
      dsimp only
      rw [hint, smul_smul]
      congr 1
      have hrec := muW_rec m (j + 1) hm (by omega) hk
      simp only [Nat.add_sub_cancel] at hrec
      have hcoeff : ((m + 2 - (j + 1) : ℕ) : ℝ) + ((m : ℝ) - 2) = ((2 * (m : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hrec, ← hcoeff]
      ring

lemma hook_U_kill_four_gen (m : ℕ) (hm : m = 3) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ m + 1)
    (u : PairVec (m + 1)) (hu : isInU u) (huw : pairDot u (wVec (m + 1)) = 0) :
    evalRep (rhoPair (m + 1) 1 (by norm_num)) (R_hook ℝ (m + 1) k) u = 0 := by
  have hfac := congrArg (fun a => evalRep (rhoPair (m + 1) 1 (by norm_num)) a u)
    (hook_factor_tn ℝ m k hk1 hk4)
  rw [evalRep_smul, LinearMap.smul_apply, evalRep_mul, evalRep_mul,
    mul_apply_eq_comp, mul_apply_eq_comp] at hfac
  let z : PairVec (m + 1) := evalRep (rhoPair (m + 1) 1 (by norm_num)) (starAlg (tElem ℝ m)) u
  have hzU : isInU z := evalRep_preserves_U _ hu
  rcases decomp_U (m := m) (by omega) hzU with ⟨u3, b3, hu3, hb3, hz⟩
  have hu30 : u3 = 0 := by
    cases hm; exact isInU_three_eq_zero hu3
  have h0p : embedPairZero (0 : PairVec m) = 0 := by funext p; simp [embedPairZero]
  rw [hu30, h0p, zero_add] at hz
  have hcm : ((m : ℝ) - 1) * ((m : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
    nlinarith
  have hbq1 : stdDot b3 (q1Vec m) = 0 := by
    have hdot : pairDot z (embedV0ToU m (q1Vec m)) = 0 := by
      change pairDot (evalRep (rhoPair (m + 1) 1 (by norm_num)) (starAlg (tElem ℝ m)) u) _ = 0
      rw [pairDot_comm, ← pairDot_evalRep_adj (by norm_num), tElem_U_q1 m (by omega)]
      simp [pairDot]
    rw [hz, pairDot_embedV0ToU hb3 (q1Vec_mem_V0 m)] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hcm
  have hbq2 : stdDot b3 (q2Vec m) = 0 := by
    have hdot : pairDot z (embedV0ToU m (q2Vec m)) = 0 := by
      change pairDot (evalRep (rhoPair (m + 1) 1 (by norm_num)) (starAlg (tElem ℝ m)) u) _ = 0
      rw [pairDot_comm, ← pairDot_evalRep_adj (by norm_num), tElem_U_q2 m (by omega),
        pairDot_smul_left, pairDot_comm, huw, mul_zero]
    rw [hz, pairDot_embedV0ToU hb3 (q2Vec_mem_V0 m)] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hcm
  have hb30_aux : ∀ (y3 : Fin 3 → ℝ), isInV0 y3 → stdDot y3 (q1Vec 3) = 0 → stdDot y3 (q2Vec 3) = 0 → y3 = 0 := by
    intro y3 hV0 h1 h2
    have hsum : y3 0 + y3 1 + y3 2 = 0 := by simpa [isInV0, Fin.sum_univ_three] using hV0
    have hd1 : y3 0 * (-2) + y3 1 * 0 + y3 2 * 2 = 0 := by
      have := h1; simp [stdDot, Fin.sum_univ_three, q1Vec] at this; linarith
    have hd2 : y3 0 * 4 + y3 1 * (-8) + y3 2 * 4 = 0 := by
      have := h2; simp [stdDot, Fin.sum_univ_three, q2Vec] at this; linarith
    funext i
    match i with
    | ⟨0, _⟩ => change y3 0 = 0; linarith
    | ⟨1, _⟩ => change y3 1 = 0; linarith
    | ⟨2, _⟩ => change y3 2 = 0; linarith
  have hb30 : b3 = 0 := by
    cases hm; exact hb30_aux b3 hb3 hbq1 hbq2
  have hz0 : evalRep (rhoPair (m + 1) 1 (by norm_num)) (starAlg (tElem ℝ m)) u = 0 := by
    change z = 0; rw [hz, hb30]; funext p; simp [embedV0ToU]
  rw [hz0, map_zero, map_zero] at hfac
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  exact (smul_eq_zero.mp hfac).resolve_left hk0

/-- On `U_n ∩ (wVec n)⊥` (`n ≥ 4`), every Rayleigh quotient of `R_hook ℝ n k` (`1 ≤ k ≤ n - 3`)
is strictly less than `muU n k` (and `≤ muU n k` for all `k ≤ n`). -/
theorem hook_U_orth_rayleigh_bounds (n : ℕ) (hn : 4 ≤ n) :
    (∀ k ≤ n, ∀ u : PairVec n, isInU u → pairDot u (wVec n) = 0 →
      pairDot u (evalRep (rhoPair n 1 (by norm_num)) (R_hook ℝ n k) u) ≤ (muU n k : ℝ) * pairDot u u) ∧
    (∀ k, 1 ≤ k → k ≤ n - 3 → ∀ u : PairVec n, isInU u → pairDot u (wVec n) = 0 → u ≠ 0 →
      pairDot u (evalRep (rhoPair n 1 (by norm_num)) (R_hook ℝ n k) u) < (muU n k : ℝ) * pairDot u u) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hkill : ∀ k, 1 ≤ k → k ≤ 4 → ∀ u : PairVec 4, isInU u → pairDot u (wVec 4) = 0 →
        evalRep (rhoPair 4 1 (by norm_num)) (R_hook ℝ 4 k) u = 0 := by
      have hgen : ∀ r : ℕ, r = 3 + 1 → ∀ k, 1 ≤ k → k ≤ r →
          ∀ u : PairVec r, isInU u → pairDot u (wVec r) = 0 →
            evalRep (rhoPair r 1 (by norm_num)) (R_hook ℝ r k) u = 0 := by
        rintro _ rfl
        exact hook_U_kill_four_gen 3 rfl
      exact hgen 4 rfl
    refine ⟨?_, ?_⟩
    · intro k hk u hu huw
      cases k with
      | zero => rw [R_hook_zero, evalRep_rhoPair_one]; simp [muU]
      | succ j =>
        rw [hkill (j + 1) (by omega) hk u hu huw]
        simp only [pairDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (pairDot_self_nonneg u)
    · intro k hk1 hk3 u hu huw hu0
      rw [hkill k hk1 (by omega) u hu huw]
      simp only [pairDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      have hpos1 : (0 : ℝ) < (muU 4 k : ℝ) := by exact_mod_cast muU_pos 4 k (by omega) hk3
      have hpos2 : 0 < pairDot u u :=
        lt_of_le_of_ne (pairDot_self_nonneg u) (Ne.symm (mt (pairDot_self_eq_zero_iff u).mp hu0))
      exact mul_pos hpos1 hpos2
  | succ m hm ih =>
    let S : Submodule ℝ (PairVec (m + 1)) :=
      { carrier := { u | isInU u ∧ pairDot u (wVec (m + 1)) = 0 }
        add_mem' := fun {a b} ha hb => ⟨fun i => by rw [vertexSum_add, ha.1 i, hb.1 i, add_zero],
          by rw [pairDot_add_left, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨fun i => by simp [vertexSum, pairExt], by simp [pairDot]⟩
        smul_mem' := fun c {a} ha => ⟨fun i => by rw [vertexSum_smul, ha.1 i, mul_zero],
          by rw [pairDot_smul_left, ha.2, mul_zero]⟩ }
    have hT_pres : ∀ k ≤ m + 1, ∀ u ∈ S,
        evalRep (rhoPair (m + 1) 1 (by norm_num)) (R_hook ℝ (m + 1) k) u ∈ S := by
      intro k hk u hu
      refine ⟨evalRep_preserves_U _ hu.1, ?_⟩
      rw [pairDot_evalRep_adj (by norm_num), starAlg_R_hook,
        hook_U_eig_wVec (m + 1) (by omega) k hk, pairDot_smul_right, hu.2, mul_zero]
    have hsym : ∀ k (x y : PairVec (m + 1)),
        (∑ p, evalRep (rhoPair (m + 1) 1 (by norm_num)) (R_hook ℝ (m + 1) k) x p * y p) =
          ∑ p, x p * evalRep (rhoPair (m + 1) 1 (by norm_num)) (R_hook ℝ (m + 1) k) y p := fun k x y => by
      simpa [pairDot, starAlg_R_hook] using pairDot_evalRep_adj (by norm_num) (R_hook ℝ (m + 1) k) x y
    -- Core eigenvalue bound on S!
    have heig_core : ∀ k (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (μ : ℝ) (u : PairVec (m + 1)),
        u ∈ S → u ≠ 0 →
        evalRep (rhoPair (m + 1) 1 (by norm_num)) (R_hook ℝ (m + 1) k) u = μ • u →
        (μ ≤ (muU (m + 1) k : ℝ)) ∧ (k ≤ m - 2 → μ < (muU (m + 1) k : ℝ)) := by
      intro k hk1 hkm μ u hu hu0 heig
      by_cases hμ0 : μ ≤ 0
      · refine ⟨le_trans hμ0 (Nat.cast_nonneg _), fun hk2 => ?_⟩
        have hpos : (0 : ℝ) < (muU (m + 1) k : ℝ) := by
          exact_mod_cast muU_pos (m + 1) k (by omega) (by omega)
        linarith
      · push Not at hμ0
        set z := evalRep (rhoPair (m + 1) 1 (by norm_num)) (starAlg (tElem ℝ m)) u
        have hzne : z ≠ 0 := by
          intro hz0
          have hfac := congrArg (fun a => evalRep (rhoPair (m + 1) 1 (by norm_num)) a u)
            (hook_factor_tn ℝ m k hk1 hkm)
          rw [evalRep_smul, LinearMap.smul_apply, heig, smul_smul, evalRep_mul, evalRep_mul,
            mul_apply_eq_comp, mul_apply_eq_comp,
            show evalRep (rhoPair (m + 1) 1 (by norm_num)) (starAlg (tElem ℝ m)) u = 0 from hz0,
            map_zero, map_zero] at hfac
          have hpos : (k : ℝ) * μ ≠ 0 := by positivity
          exact hu0 ((smul_eq_zero.mp hfac).resolve_left hpos)
        rcases decomp_U (m := m) (by omega) (evalRep_preserves_U _ hu.1) with ⟨um, bm, hum, hbm, hz_raw⟩
        have hz : z = embedPairZero um + embedV0ToU m bm := hz_raw
        have hum_w : pairDot um (wVec m) = 0 := by
          have hdot : pairDot z (embedPairZero (wVec m)) = 0 := by
            rw [show z = evalRep (rhoPair (m + 1) 1 (by norm_num)) (starAlg (tElem ℝ m)) u from rfl,
              pairDot_comm, ← pairDot_evalRep_adj (by norm_num), tElem_U_wVec m hm,
              pairDot_smul_left, pairDot_comm, hu.2, mul_zero]
          have hwU : isInU (wVec m) := projU_mem_U (by omega) (dVec m)
          rw [hz, pairDot_add_left, pairDot_embedPairZero,
            pairDot_comm (embedV0ToU m bm), pairDot_embedPairZero_embedV0ToU hwU,
            add_zero] at hdot
          exact hdot
        have hbm_q1 : stdDot bm (q1Vec m) = 0 := by
          have hdot : pairDot z (embedV0ToU m (q1Vec m)) = 0 := by
            rw [show z = evalRep (rhoPair (m + 1) 1 (by norm_num)) (starAlg (tElem ℝ m)) u from rfl,
              pairDot_comm, ← pairDot_evalRep_adj (by norm_num), tElem_U_q1 m (by omega)]
            simp [pairDot]
          rw [hz, pairDot_add_left, pairDot_embedPairZero_embedV0ToU hum, zero_add,
            pairDot_embedV0ToU hbm (q1Vec_mem_V0 m)] at hdot
          have hc : ((m : ℝ) - 1) * ((m : ℝ) - 2) ≠ 0 := by
            have : (4 : ℝ) ≤ m := by exact_mod_cast hm
            nlinarith
          exact (mul_eq_zero.mp hdot).resolve_left hc
        have hbm_q2 : stdDot bm (q2Vec m) = 0 := by
          have hdot : pairDot z (embedV0ToU m (q2Vec m)) = 0 := by
            rw [show z = evalRep (rhoPair (m + 1) 1 (by norm_num)) (starAlg (tElem ℝ m)) u from rfl,
              pairDot_comm, ← pairDot_evalRep_adj (by norm_num), tElem_U_q2 m (by omega),
              pairDot_smul_left, pairDot_comm, hu.2, mul_zero]
          rw [hz, pairDot_add_left, pairDot_embedPairZero_embedV0ToU hum, zero_add,
            pairDot_embedV0ToU hbm (q2Vec_mem_V0 m)] at hdot
          have hc : ((m : ℝ) - 1) * ((m : ℝ) - 2) ≠ 0 := by
            have : (4 : ℝ) ≤ m := by exact_mod_cast hm
            nlinarith
          exact (mul_eq_zero.mp hdot).resolve_left hc
        -- Apply adjoint hook_intertwine_tn_star to u, yielding B_{m, k} z = μ • z!
        have hint := congrArg (fun a => evalRep (rhoPair (m + 1) 1 (by norm_num)) a u)
          (hook_intertwine_tn_star m k hk1 hkm)
        simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
          LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoPair_one] at hint
        rw [heig, map_smul] at hint
        -- Split z = embedPairZero um + embedV0ToU m bm on both sides of hint!
        set Ru1 := evalRep (rhoPair m 1 (by norm_num)) (R_hook ℝ m k) um
        set Ru0 := evalRep (rhoPair m 1 (by norm_num)) (R_hook ℝ m (k - 1)) um
        set Rb1 := evalRep (rhoStd m) (R_hook ℝ m k) bm
        set Rb0 := evalRep (rhoStd m) (R_hook ℝ m (k - 1)) bm
        have hRu0U : isInU Ru0 := evalRep_preserves_U _ hum
        have hRu1U : isInU Ru1 := evalRep_preserves_U _ hum
        have hRb0V0 : isInV0 Rb0 := by
          unfold Rb0 isInV0
          simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun w _ => by rw [← Finset.mul_sum, rhoStd_preserves_V0 w hbm, mul_zero]
        have hRb1V0 : isInV0 Rb1 := by
          unfold Rb1 isInV0
          simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun w _ => by rw [← Finset.mul_sum, rhoStd_preserves_V0 w hbm, mul_zero]
        have hBz : μ • z =
            (embedPairZero Ru1 + (((m + 2 - k : ℕ) : ℝ) + ((m : ℝ) - 2)) • embedPairZero Ru0) +
            (embedV0ToU m Rb1 + ((m + 2 - k : ℕ) : ℝ) • embedV0ToU m Rb0) := by
          rw [hint]
          rw [hz_raw, map_add, map_add, map_add,
            embedAlg_rhoPair_embedPairZero, embedAlg_rhoPair_embedPairZero,
            embedAlg_rhoPair_embedV0ToU, embedAlg_rhoPair_embedV0ToU,
            jmElem_rhoPair_embedPairZero (by norm_num) hRu0U,
            jmElem_rhoPair_embedV0ToU hRb0V0, add_zero, smul_add, add_smul]
          abel
        -- Pair hBz with z = embedPairZero um + embedV0ToU m bm!
        have hdot := congrArg (fun v => pairDot z v) hBz
        rw [pairDot_smul_right, pairDot_add_right, pairDot_add_right, pairDot_add_right,
          pairDot_smul_right, pairDot_smul_right] at hdot
        have hdot_z_z : pairDot z z = pairDot um um + ((m : ℝ) - 1) * ((m : ℝ) - 2) * stdDot bm bm := by
          rw [hz, pairDot_add_left, pairDot_add_right, pairDot_add_right, pairDot_embedPairZero,
            pairDot_embedPairZero_embedV0ToU hum, pairDot_comm (embedV0ToU m bm),
            pairDot_embedPairZero_embedV0ToU hum, pairDot_embedV0ToU hbm hbm]
          ring
        have hdot_z_Ru1 : pairDot z (embedPairZero Ru1) = pairDot um Ru1 := by
          rw [hz, pairDot_add_left, pairDot_embedPairZero,
            pairDot_comm (embedV0ToU m bm), pairDot_embedPairZero_embedV0ToU hRu1U, add_zero]
        have hdot_z_Ru0 : pairDot z (embedPairZero Ru0) = pairDot um Ru0 := by
          rw [hz, pairDot_add_left, pairDot_embedPairZero,
            pairDot_comm (embedV0ToU m bm), pairDot_embedPairZero_embedV0ToU hRu0U, add_zero]
        have hdot_z_Rb1 : pairDot z (embedV0ToU m Rb1) =
            ((m : ℝ) - 1) * ((m : ℝ) - 2) * stdDot bm Rb1 := by
          rw [hz, pairDot_add_left, pairDot_embedPairZero_embedV0ToU hum, zero_add,
            pairDot_embedV0ToU hbm hRb1V0]
        have hdot_z_Rb0 : pairDot z (embedV0ToU m Rb0) =
            ((m : ℝ) - 1) * ((m : ℝ) - 2) * stdDot bm Rb0 := by
          rw [hz, pairDot_add_left, pairDot_embedPairZero_embedV0ToU hum, zero_add,
            pairDot_embedV0ToU hbm hRb0V0]
        rw [hdot_z_z, hdot_z_Ru1, hdot_z_Ru0, hdot_z_Rb1, hdot_z_Rb0] at hdot
        -- Now bound the um part and the bm part!
        have hcm_pos : 0 < ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
          have : (4 : ℝ) ≤ m := by exact_mod_cast hm
          nlinarith
        have hcoefU : ((m + 2 - k : ℕ) : ℝ) + ((m : ℝ) - 2) = ((2 * m - k : ℤ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcoefU_pos : (0 : ℝ) < ((2 * m - k : ℤ) : ℝ) := by
          have : (0 : ℤ) < 2 * m - k := by omega
          exact_mod_cast this
        have hcoefB : ((m + 2 - k : ℕ) : ℝ) = ((m + 2 - k : ℤ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcoefB_nn : (0 : ℝ) ≤ ((m + 2 - k : ℤ) : ℝ) := by
          have : (0 : ℤ) ≤ m + 2 - k := by omega
          exact_mod_cast this
        have hRu1_le : pairDot um Ru1 ≤ (muU m k : ℝ) * pairDot um um := by
          by_cases hk' : k ≤ m
          · exact ih.1 k hk' um hum hum_w
          · have h0 : R_hook ℝ m k = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hk']; simp
            simp [Ru1, h0, evalRep_zero, pairDot]
            exact mul_nonneg (Nat.cast_nonneg _) (pairDot_self_nonneg um)
        have hRu0_le : pairDot um Ru0 ≤ (muU m (k - 1) : ℝ) * pairDot um um :=
          ih.1 (k - 1) (by omega) um hum hum_w
        have hRb1_le : stdDot bm Rb1 ≤ (E3Seq m k : ℝ) * stdDot bm bm := by
          by_cases hk' : k ≤ m
          · exact V0_orth_q1_q2_rayleigh_le m hm k hk' bm hbm hbm_q1 hbm_q2
          · have h0 : R_hook ℝ m k = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hk']; simp
            simp [Rb1, h0, evalRep_zero, stdDot]
            exact mul_nonneg (Nat.cast_nonneg _) (stdDot_self_nonneg bm)
        have hRb0_le : stdDot bm Rb0 ≤ (E3Seq m (k - 1) : ℝ) * stdDot bm bm :=
          V0_orth_q1_q2_rayleigh_le m hm (k - 1) (by omega) bm hbm hbm_q1 hbm_q2
        have hrecU := muU_rec m k hm hk1 hkm
        have hE3_le_muU : (E3Seq m k : ℝ) + ((m + 2 - k : ℤ) : ℝ) * (E3Seq m (k - 1) : ℝ) ≤
            (muU (m + 1) k : ℝ) := by
          by_cases hk2 : k ≤ m - 2
          · exact (E3Seq_step_lt_muU m k hm hk1 hk2).le
          · have hc1 : E3Seq m k = 0 := by unfold E3Seq; simp [Nat.choose_eq_zero_of_lt (by omega : m - 4 < k)]
            have hc2 : E3Seq m (k - 1) = 0 := by unfold E3Seq; simp [Nat.choose_eq_zero_of_lt (by omega : m - 4 < k - 1)]
            rw [hc1, hc2]; simp
        have hzpos : 0 < pairDot um um + ((m : ℝ) - 1) * ((m : ℝ) - 2) * stdDot bm bm := by
          rw [← hdot_z_z]
          exact lt_of_le_of_ne (pairDot_self_nonneg z) (Ne.symm (mt (pairDot_self_eq_zero_iff z).mp hzne))
        have hle_both : μ ≤ (muU (m + 1) k : ℝ) := by
          have hmul : μ * (pairDot um um + ((m : ℝ) - 1) * ((m : ℝ) - 2) * stdDot bm bm) ≤
              (muU (m + 1) k : ℝ) * (pairDot um um + ((m : ℝ) - 1) * ((m : ℝ) - 2) * stdDot bm bm) := by
            have hU_part : pairDot um Ru1 + ((2 * m - k : ℤ) : ℝ) * pairDot um Ru0 ≤
                (muU (m + 1) k : ℝ) * pairDot um um := by
              rw [hrecU]
              have h0' := mul_le_mul_of_nonneg_left hRu0_le hcoefU_pos.le
              linarith only [hRu1_le, h0']
            have hB_part : stdDot bm Rb1 + ((m + 2 - k : ℤ) : ℝ) * stdDot bm Rb0 ≤
                (muU (m + 1) k : ℝ) * stdDot bm bm := by
              have h1 : stdDot bm Rb1 + ((m + 2 - k : ℤ) : ℝ) * stdDot bm Rb0 ≤
                  ((E3Seq m k : ℝ) + ((m + 2 - k : ℤ) : ℝ) * (E3Seq m (k - 1) : ℝ)) * stdDot bm bm := by
                have h0' := mul_le_mul_of_nonneg_left hRb0_le hcoefB_nn
                linarith only [hRb1_le, h0']
              exact le_trans h1 (mul_le_mul_of_nonneg_right hE3_le_muU (stdDot_self_nonneg bm))
            rw [hdot, hcoefU, hcoefB]
            have hB' := mul_le_mul_of_nonneg_left hB_part hcm_pos.le
            linarith only [hU_part, hB']
          exact le_of_mul_le_mul_right hmul hzpos
        refine ⟨hle_both, fun hk2 => ?_⟩
        have hE3_lt := E3Seq_step_lt_muU m k hm hk1 hk2
        have hmul_lt : μ * (pairDot um um + ((m : ℝ) - 1) * ((m : ℝ) - 2) * stdDot bm bm) <
            (muU (m + 1) k : ℝ) * (pairDot um um + ((m : ℝ) - 1) * ((m : ℝ) - 2) * stdDot bm bm) := by
          have hU_le : pairDot um Ru1 + ((2 * m - k : ℤ) : ℝ) * pairDot um Ru0 ≤
              (muU (m + 1) k : ℝ) * pairDot um um := by
            rw [hrecU]
            have h0' := mul_le_mul_of_nonneg_left hRu0_le hcoefU_pos.le
            linarith only [hRu1_le, h0']
          have hB_le : stdDot bm Rb1 + ((m + 2 - k : ℤ) : ℝ) * stdDot bm Rb0 ≤
              (muU (m + 1) k : ℝ) * stdDot bm bm := by
            have h1 : stdDot bm Rb1 + ((m + 2 - k : ℤ) : ℝ) * stdDot bm Rb0 ≤
                ((E3Seq m k : ℝ) + ((m + 2 - k : ℤ) : ℝ) * (E3Seq m (k - 1) : ℝ)) * stdDot bm bm := by
              have h0' := mul_le_mul_of_nonneg_left hRb0_le hcoefB_nn
              linarith only [hRb1_le, h0']
            exact le_trans h1 (mul_le_mul_of_nonneg_right hE3_lt.le (stdDot_self_nonneg bm))
          by_cases hbm0 : bm = 0
          · have humne : um ≠ 0 := by
              intro hum0
              apply hzne
              rw [hz, hum0, hbm0]
              funext p; simp [embedPairZero, embedV0ToU]
            have hU_lt : pairDot um Ru1 + ((2 * m - k : ℤ) : ℝ) * pairDot um Ru0 <
                (muU (m + 1) k : ℝ) * pairDot um um := by
              rw [hrecU]
              by_cases hk_le : k ≤ m - 3
              · have h1 := ih.2 k hk1 hk_le um hum hum_w humne
                have h0' := mul_le_mul_of_nonneg_left hRu0_le hcoefU_pos.le
                linarith only [h1, h0']
              · have hkeq : k = m - 2 := by omega
                have hk0_lt : pairDot um Ru0 < (muU m (k - 1) : ℝ) * pairDot um um :=
                  ih.2 (k - 1) (by omega) (by omega) um hum hum_w humne
                have h0' := mul_lt_mul_of_pos_left hk0_lt hcoefU_pos
                linarith only [hRu1_le, h0']
            rw [hdot, hcoefU, hcoefB]
            have hB' := mul_le_mul_of_nonneg_left hB_le hcm_pos.le
            linarith only [hU_lt, hB']
          · have hbmpos : 0 < stdDot bm bm :=
              lt_of_le_of_ne (stdDot_self_nonneg bm) (Ne.symm (mt (stdDot_self_eq_zero_iff bm).mp hbm0))
            have hB_lt : stdDot bm Rb1 + ((m + 2 - k : ℤ) : ℝ) * stdDot bm Rb0 <
                (muU (m + 1) k : ℝ) * stdDot bm bm := by
              have h1 : stdDot bm Rb1 + ((m + 2 - k : ℤ) : ℝ) * stdDot bm Rb0 ≤
                  ((E3Seq m k : ℝ) + ((m + 2 - k : ℤ) : ℝ) * (E3Seq m (k - 1) : ℝ)) * stdDot bm bm := by
                have h0' := mul_le_mul_of_nonneg_left hRb0_le hcoefB_nn
                linarith only [hRb1_le, h0']
              exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right hE3_lt hbmpos)
            rw [hdot, hcoefU, hcoefB]
            have hB' := mul_lt_mul_of_pos_left hB_lt hcm_pos
            linarith only [hU_le, hB']
        exact lt_of_mul_lt_mul_right hmul_lt hzpos.le
    refine ⟨?_, ?_⟩
    · intro k hk u hu huw
      cases k with
      | zero => rw [R_hook_zero, evalRep_rhoPair_one]; simp [muU]
      | succ j =>
        exact rayleigh_le_of_eig_le S
          (evalRep (rhoPair (m + 1) 1 (by norm_num)) (R_hook ℝ (m + 1) (j + 1)))
          (hT_pres (j + 1) hk) (hsym (j + 1)) (muU (m + 1) (j + 1) : ℝ)
          (fun μ v hv hv0 heig => (heig_core (j + 1) (by omega) hk μ v hv hv0 heig).1)
          u ⟨hu, huw⟩
    · intro k hk1 hk3 u hu huw hu0
      exact rayleigh_lt_of_eig_lt S
        (evalRep (rhoPair (m + 1) 1 (by norm_num)) (R_hook ℝ (m + 1) k))
        (hT_pres k (by omega)) (hsym k) (muU (m + 1) k : ℝ)
        (fun μ v hv hv0 heig => (heig_core k hk1 (by omega) μ v hv hv0 heig).2 (by omega))
        u ⟨hu, huw⟩ hu0

/-- On `W_n ∩ (gVec n)⊥` (`n ≥ 3`), every Rayleigh quotient of `R_hook ℝ n k` (`1 ≤ k ≤ n - 2`)
is strictly less than `muW n k` (and `≤ muW n k` for all `k ≤ n`). -/
theorem hook_W_orth_rayleigh_bounds (n : ℕ) (hn : 3 ≤ n) :
    (∀ k ≤ n, ∀ u : PairVec n, isInW u → pairDot u (gVec n) = 0 →
      pairDot u (evalRep (rhoPair n (-1) (by norm_num)) (R_hook ℝ n k) u) ≤ (muW n k : ℝ) * pairDot u u) ∧
    (∀ k, 1 ≤ k → k ≤ n - 2 → ∀ u : PairVec n, isInW u → pairDot u (gVec n) = 0 → u ≠ 0 →
      pairDot u (evalRep (rhoPair n (-1) (by norm_num)) (R_hook ℝ n k) u) < (muW n k : ℝ) * pairDot u u) := by
  induction n, hn using Nat.le_induction with
  | base =>
    -- W_3 is 1-dimensional, spanned by gVec 3! So W_3 ∩ (gVec 3)⊥ = {0}!
    have hzero : ∀ u : PairVec 3, isInW u → pairDot u (gVec 3) = 0 → u = 0 := by
      intro u hu hug
      have h0 := hu 0
      have h1 := hu 1
      unfold vertexSum at h0 h1
      simp [Fin.sum_univ_three, pairExt_lt, pairExt_gt, pairExt_self] at h0 h1
      have hdot := hug
      unfold pairDot at hdot
      let p01 : PairIdx 3 := ⟨(0, 1), by decide⟩
      let p02 : PairIdx 3 := ⟨(0, 2), by decide⟩
      let p12 : PairIdx 3 := ⟨(1, 2), by decide⟩
      have hg01 : gVec 3 p01 = 1 / 3 := by rw [gVec_apply (by omega)]; norm_num [p01]
      have hg02 : gVec 3 p02 = -1 / 3 := by rw [gVec_apply (by omega)]; norm_num [p02]
      have hg12 : gVec 3 p12 = 1 / 3 := by rw [gVec_apply (by omega)]; norm_num [p12]
      have hcard : (Finset.univ : Finset (PairIdx 3)) = {p01, p02, p12} := by
        ext p; rcases p with ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp [p01, p02, p12] at hab ⊢
      have hm1 : p01 ∉ ({p02, p12} : Finset (PairIdx 3)) := by decide
      have hm2 : p02 ∉ ({p12} : Finset (PairIdx 3)) := by decide
      rw [hcard, Finset.sum_insert hm1, Finset.sum_insert hm2,
        Finset.sum_singleton, hg01, hg02, hg12] at hdot
      funext p; rcases p with ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;> simp at hab <;> simp [p01, p02, p12] at hdot ⊢ <;> linarith
    refine ⟨?_, ?_⟩
    · intro k _ u hu hug
      rw [hzero u hu hug]; simp [pairDot]
    · intro k _ _ u hu hug hu0
      exact absurd (hzero u hu hug) hu0
  | succ m hm ih =>
    let S : Submodule ℝ (PairVec (m + 1)) :=
      { carrier := { u | isInW u ∧ pairDot u (gVec (m + 1)) = 0 }
        add_mem' := fun {a b} ha hb => ⟨fun i => by rw [vertexSum_add, ha.1 i, hb.1 i, add_zero],
          by rw [pairDot_add_left, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨fun i => by simp [vertexSum, pairExt], by simp [pairDot]⟩
        smul_mem' := fun c {a} ha => ⟨fun i => by rw [vertexSum_smul, ha.1 i, mul_zero],
          by rw [pairDot_smul_left, ha.2, mul_zero]⟩ }
    have hT_pres : ∀ k ≤ m + 1, ∀ u ∈ S,
        evalRep (rhoPair (m + 1) (-1) (by norm_num)) (R_hook ℝ (m + 1) k) u ∈ S := by
      intro k hk u hu
      refine ⟨evalRep_preserves_W _ hu.1, ?_⟩
      rw [pairDot_evalRep_adj (by norm_num), starAlg_R_hook,
        hook_W_eig_gVec (m + 1) (by omega) k hk, pairDot_smul_right, hu.2, mul_zero]
    have hsym : ∀ k (x y : PairVec (m + 1)),
        (∑ p, evalRep (rhoPair (m + 1) (-1) (by norm_num)) (R_hook ℝ (m + 1) k) x p * y p) =
          ∑ p, x p * evalRep (rhoPair (m + 1) (-1) (by norm_num)) (R_hook ℝ (m + 1) k) y p := fun k x y => by
      simpa [pairDot, starAlg_R_hook] using pairDot_evalRep_adj (by norm_num) (R_hook ℝ (m + 1) k) x y
    have heig_core : ∀ k (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (μ : ℝ) (u : PairVec (m + 1)),
        u ∈ S → u ≠ 0 →
        evalRep (rhoPair (m + 1) (-1) (by norm_num)) (R_hook ℝ (m + 1) k) u = μ • u →
        (μ ≤ (muW (m + 1) k : ℝ)) ∧ (k ≤ m - 1 → μ < (muW (m + 1) k : ℝ)) := by
      intro k hk1 hkm μ u hu hu0 heig
      by_cases hμ0 : μ ≤ 0
      · refine ⟨le_trans hμ0 (Nat.cast_nonneg _), fun hk2 => ?_⟩
        have hpos : (0 : ℝ) < (muW (m + 1) k : ℝ) := by
          exact_mod_cast muW_pos (m + 1) k (by omega) (by omega)
        linarith
      · push Not at hμ0
        set z := evalRep (rhoPair (m + 1) (-1) (by norm_num)) (starAlg (tElem ℝ m)) u
        have hzne : z ≠ 0 := by
          intro hz0
          have hfac := congrArg (fun a => evalRep (rhoPair (m + 1) (-1) (by norm_num)) a u)
            (hook_factor_tn ℝ m k hk1 hkm)
          rw [evalRep_smul, LinearMap.smul_apply, heig, smul_smul, evalRep_mul, evalRep_mul,
            mul_apply_eq_comp, mul_apply_eq_comp,
            show evalRep (rhoPair (m + 1) (-1) (by norm_num)) (starAlg (tElem ℝ m)) u = 0 from hz0,
            map_zero, map_zero] at hfac
          have hpos : (k : ℝ) * μ ≠ 0 := by positivity
          exact hu0 ((smul_eq_zero.mp hfac).resolve_left hpos)
        rcases decomp_W (m := m) (by omega) (evalRep_preserves_W _ hu.1) with ⟨um, bm, hum, hbm, hz_raw⟩
        have hz : z = embedPairZero um + embedV0ToW m bm := hz_raw
        have hum_g : pairDot um (gVec m) = 0 := by
          have hdot : pairDot z (embedPairZero (gVec m)) = 0 := by
            rw [show z = evalRep (rhoPair (m + 1) (-1) (by norm_num)) (starAlg (tElem ℝ m)) u from rfl,
              pairDot_comm, ← pairDot_evalRep_adj (by norm_num), tElem_W_gVec m hm,
              pairDot_smul_left, pairDot_comm, hu.2, mul_zero]
          have hgW : isInW (gVec m) := projW_mem_W (by omega) (fVec m)
          rw [hz, pairDot_add_left, pairDot_embedPairZero,
            pairDot_comm (embedV0ToW m bm), pairDot_embedPairZero_embedV0ToW hgW,
            add_zero] at hdot
          exact hdot
        have hbm_q1 : stdDot bm (q1Vec m) = 0 := by
          have hdot : pairDot z (embedV0ToW m (q1Vec m)) = 0 := by
            rw [show z = evalRep (rhoPair (m + 1) (-1) (by norm_num)) (starAlg (tElem ℝ m)) u from rfl,
              pairDot_comm, ← pairDot_evalRep_adj (by norm_num), tElem_W_q1 m (by omega),
              pairDot_smul_left, pairDot_comm, hu.2, mul_zero]
          rw [hz, pairDot_add_left, pairDot_embedPairZero_embedV0ToW hum, zero_add,
            pairDot_embedV0ToW hbm (q1Vec_mem_V0 m)] at hdot
          have hc : (m : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
          exact (mul_eq_zero.mp hdot).resolve_left hc
        have hint := congrArg (fun a => evalRep (rhoPair (m + 1) (-1) (by norm_num)) a u)
          (hook_intertwine_tn_star m k hk1 hkm)
        simp only [evalRep_mul, evalRep_add, evalRep_smul, mul_apply_eq_comp,
          LinearMap.add_apply, LinearMap.smul_apply, evalRep_rhoPair_one] at hint
        rw [heig, map_smul] at hint
        set Ru1 := evalRep (rhoPair m (-1) (by norm_num)) (R_hook ℝ m k) um
        set Ru0 := evalRep (rhoPair m (-1) (by norm_num)) (R_hook ℝ m (k - 1)) um
        set Rb1 := evalRep (rhoStd m) (R_hook ℝ m k) bm
        set Rb0 := evalRep (rhoStd m) (R_hook ℝ m (k - 1)) bm
        have hRu0W : isInW Ru0 := evalRep_preserves_W _ hum
        have hRu1W : isInW Ru1 := evalRep_preserves_W _ hum
        have hRb0V0 : isInV0 Rb0 := by
          unfold Rb0 isInV0
          simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun w _ => by rw [← Finset.mul_sum, rhoStd_preserves_V0 w hbm, mul_zero]
        have hRb1V0 : isInV0 Rb1 := by
          unfold Rb1 isInV0
          simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun w _ => by rw [← Finset.mul_sum, rhoStd_preserves_V0 w hbm, mul_zero]
        have hBz : μ • z =
            (embedPairZero Ru1 + (((m + 2 - k : ℕ) : ℝ) + ((m : ℝ) - 2)) • embedPairZero Ru0) +
            (embedV0ToW m Rb1 + (((m + 2 - k : ℕ) : ℝ) + (-2 : ℝ)) • embedV0ToW m Rb0) := by
          rw [hint]
          rw [hz_raw, map_add, map_add, map_add,
            embedAlg_rhoPair_embedPairZero, embedAlg_rhoPair_embedPairZero,
            embedAlg_rhoPair_embedV0ToW, embedAlg_rhoPair_embedV0ToW,
            jmElem_rhoPair_embedPairZero (by norm_num) hRu0W,
            jmElem_rhoPair_embedV0ToW hRb0V0, smul_add, add_smul, add_smul]
          abel
        have hdot := congrArg (fun v => pairDot z v) hBz
        rw [pairDot_smul_right, pairDot_add_right, pairDot_add_right, pairDot_add_right,
          pairDot_smul_right, pairDot_smul_right] at hdot
        have hdot_z_z : pairDot z z = pairDot um um + (m : ℝ) * ((m : ℝ) + 1) * stdDot bm bm := by
          rw [hz, pairDot_add_left, pairDot_add_right, pairDot_add_right, pairDot_embedPairZero,
            pairDot_embedPairZero_embedV0ToW hum, pairDot_comm (embedV0ToW m bm),
            pairDot_embedPairZero_embedV0ToW hum, pairDot_embedV0ToW hbm hbm]
          ring
        have hdot_z_Ru1 : pairDot z (embedPairZero Ru1) = pairDot um Ru1 := by
          rw [hz, pairDot_add_left, pairDot_embedPairZero,
            pairDot_comm (embedV0ToW m bm), pairDot_embedPairZero_embedV0ToW hRu1W, add_zero]
        have hdot_z_Ru0 : pairDot z (embedPairZero Ru0) = pairDot um Ru0 := by
          rw [hz, pairDot_add_left, pairDot_embedPairZero,
            pairDot_comm (embedV0ToW m bm), pairDot_embedPairZero_embedV0ToW hRu0W, add_zero]
        have hdot_z_Rb1 : pairDot z (embedV0ToW m Rb1) =
            (m : ℝ) * ((m : ℝ) + 1) * stdDot bm Rb1 := by
          rw [hz, pairDot_add_left, pairDot_embedPairZero_embedV0ToW hum, zero_add,
            pairDot_embedV0ToW hbm hRb1V0]
        have hdot_z_Rb0 : pairDot z (embedV0ToW m Rb0) =
            (m : ℝ) * ((m : ℝ) + 1) * stdDot bm Rb0 := by
          rw [hz, pairDot_add_left, pairDot_embedPairZero_embedV0ToW hum, zero_add,
            pairDot_embedV0ToW hbm hRb0V0]
        rw [hdot_z_z, hdot_z_Ru1, hdot_z_Ru0, hdot_z_Rb1, hdot_z_Rb0] at hdot
        have hcm_pos : 0 < (m : ℝ) * ((m : ℝ) + 1) := by positivity
        have hcoefW : ((m + 2 - k : ℕ) : ℝ) + ((m : ℝ) - 2) = ((2 * m - k : ℤ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcoefW_pos : (0 : ℝ) < ((2 * m - k : ℤ) : ℝ) := by
          have : (0 : ℤ) < 2 * m - k := by omega
          exact_mod_cast this
        have hcoefB : ((m + 2 - k : ℕ) : ℝ) + (-2 : ℝ) = ((m - k : ℤ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hRu1_le : pairDot um Ru1 ≤ (muW m k : ℝ) * pairDot um um := by
          by_cases hk' : k ≤ m
          · exact ih.1 k hk' um hum hum_g
          · have h0 : R_hook ℝ m k = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hk']; simp
            simp [Ru1, h0, evalRep_zero, pairDot]
            exact mul_nonneg (Nat.cast_nonneg _) (pairDot_self_nonneg um)
        have hRu0_le : pairDot um Ru0 ≤ (muW m (k - 1) : ℝ) * pairDot um um :=
          ih.1 (k - 1) (by omega) um hum hum_g
        have hRb1_le : stdDot bm Rb1 ≤ (E2Seq m k : ℝ) * stdDot bm bm := by
          by_cases hk' : k ≤ m
          · exact V0_orth_q1_rayleigh_le m hm k hk' bm hbm hbm_q1
          · have h0 : R_hook ℝ m k = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hk']; simp
            simp [Rb1, h0, evalRep_zero, stdDot]
            exact mul_nonneg (Nat.cast_nonneg _) (stdDot_self_nonneg bm)
        have hRb0_le : stdDot bm Rb0 ≤ (E2Seq m (k - 1) : ℝ) * stdDot bm bm :=
          V0_orth_q1_rayleigh_le m hm (k - 1) (by omega) bm hbm hbm_q1
        have hB_bound : stdDot bm Rb1 + ((m - k : ℤ) : ℝ) * stdDot bm Rb0 ≤
            ((E2Seq m k : ℝ) + ((m - k : ℤ) : ℝ) * (E2Seq m (k - 1) : ℝ)) * stdDot bm bm := by
          by_cases hkm' : k ≤ m
          · have hnn : (0 : ℝ) ≤ ((m - k : ℤ) : ℝ) := by
              have : (0 : ℤ) ≤ m - k := by omega
              exact_mod_cast this
            nlinarith [hRb1_le, hRb0_le, hnn]
          · have hkeq : k = m + 1 := by omega
            have hR1_0 : Rb1 = 0 := by
              have h0 : R_hook ℝ m k = 0 := by ext w; rw [R_hook_coeff, ite_eq_right hkm']; simp
              simp [Rb1, h0, evalRep_zero]
            have hR0_0 : Rb0 = 0 := by
              have hkm1 : k - 1 = m := by omega
              funext i
              change evalRep (rhoStd m) (R_hook ℝ m (k - 1)) bm i = 0
              rw [hkm1]
              have hcoeff1 : ∀ w : Equiv.Perm (Fin m), (R_hook ℝ m m).coeff w = 1 := by
                intro w
                rw [R_hook_coeff, ite_eq_left (le_refl m)]
                unfold hookCount
                have hfilt : (Finset.univ : Finset (Finset (Fin m))).filter
                    (fun S => S.card = m - m ∧ isSubsetIncreasing S w) = {∅} := by
                  ext S
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_self,
                    Finset.card_eq_zero, Finset.mem_singleton]
                  exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; intro i hi; exact absurd hi (Finset.notMem_empty _)⟩⟩
                rw [hfilt, Finset.card_singleton]; norm_num
              simp only [evalRep, hcoeff1, one_smul, LinearMap.sum_apply, Finset.sum_apply]
              change ∑ w : Equiv.Perm (Fin m), bm (w⁻¹ i) = 0
              have hsym : ∀ j : Fin m, (∑ w : Equiv.Perm (Fin m), bm (w⁻¹ j)) =
                  ∑ w : Equiv.Perm (Fin m), bm (w⁻¹ i) := by
                intro j
                refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ fun w => ?_
                simp [mul_inv_rev]
              have htot : (m : ℝ) * (∑ w : Equiv.Perm (Fin m), bm (w⁻¹ i)) = 0 := by
                calc (m : ℝ) * (∑ w : Equiv.Perm (Fin m), bm (w⁻¹ i))
                    = ∑ j : Fin m, ∑ w : Equiv.Perm (Fin m), bm (w⁻¹ j) := by
                        simp_rw [hsym, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                          nsmul_eq_mul]
                  _ = ∑ w : Equiv.Perm (Fin m), ∑ j : Fin m, bm (w⁻¹ j) := Finset.sum_comm
                  _ = ∑ w : Equiv.Perm (Fin m), (0 : ℝ) :=
                        Finset.sum_congr rfl fun w _ => rhoStd_preserves_V0 w hbm
                  _ = 0 := Finset.sum_const_zero
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              exact (mul_eq_zero.mp htot).resolve_left hm0
            have hE1_0 : E2Seq m k = 0 := by
              unfold E2Seq; simp [Nat.choose_eq_zero_of_lt (by omega : m - 3 < k)]
            have hE0_0 : E2Seq m (k - 1) = 0 := by
              unfold E2Seq; simp [Nat.choose_eq_zero_of_lt (by omega : m - 3 < k - 1)]
            rw [hR1_0, hR0_0, hE1_0, hE0_0]
            simp [stdDot]
        have hrecW := muW_rec m k hm hk1 hkm
        have hE2_le_muW : (E2Seq m k : ℝ) + ((m - k : ℤ) : ℝ) * (E2Seq m (k - 1) : ℝ) ≤
            (muW (m + 1) k : ℝ) := by
          by_cases hk2 : k ≤ m - 1
          · exact (E2Seq_step_lt_muW m k hm hk1 hk2).le
          · have hc1 : E2Seq m k = 0 := by unfold E2Seq; simp [Nat.choose_eq_zero_of_lt (by omega : m - 3 < k)]
            have hc2 : E2Seq m (k - 1) = 0 := by unfold E2Seq; simp [Nat.choose_eq_zero_of_lt (by omega : m - 3 < k - 1)]
            rw [hc1, hc2]; simp
        have hzpos : 0 < pairDot um um + (m : ℝ) * ((m : ℝ) + 1) * stdDot bm bm := by
          rw [← hdot_z_z]
          exact lt_of_le_of_ne (pairDot_self_nonneg z) (Ne.symm (mt (pairDot_self_eq_zero_iff z).mp hzne))
        have hle_both : μ ≤ (muW (m + 1) k : ℝ) := by
          have hmul : μ * (pairDot um um + (m : ℝ) * ((m : ℝ) + 1) * stdDot bm bm) ≤
              (muW (m + 1) k : ℝ) * (pairDot um um + (m : ℝ) * ((m : ℝ) + 1) * stdDot bm bm) := by
            have hU_part : pairDot um Ru1 + ((2 * m - k : ℤ) : ℝ) * pairDot um Ru0 ≤
                (muW (m + 1) k : ℝ) * pairDot um um := by
              rw [hrecW]
              have h0' := mul_le_mul_of_nonneg_left hRu0_le hcoefW_pos.le
              linarith only [hRu1_le, h0']
            have hB_part : stdDot bm Rb1 + ((m - k : ℤ) : ℝ) * stdDot bm Rb0 ≤
                (muW (m + 1) k : ℝ) * stdDot bm bm :=
              le_trans hB_bound (mul_le_mul_of_nonneg_right hE2_le_muW (stdDot_self_nonneg bm))
            rw [hdot, hcoefW, hcoefB]
            have hB' := mul_le_mul_of_nonneg_left hB_part hcm_pos.le
            linarith only [hU_part, hB']
          exact le_of_mul_le_mul_right hmul hzpos
        refine ⟨hle_both, fun hk2 => ?_⟩
        have hE2_lt := E2Seq_step_lt_muW m k hm hk1 hk2
        have hmul_lt : μ * (pairDot um um + (m : ℝ) * ((m : ℝ) + 1) * stdDot bm bm) <
            (muW (m + 1) k : ℝ) * (pairDot um um + (m : ℝ) * ((m : ℝ) + 1) * stdDot bm bm) := by
          have hU_le : pairDot um Ru1 + ((2 * m - k : ℤ) : ℝ) * pairDot um Ru0 ≤
              (muW (m + 1) k : ℝ) * pairDot um um := by
            rw [hrecW]
            have h0' := mul_le_mul_of_nonneg_left hRu0_le hcoefW_pos.le
            linarith only [hRu1_le, h0']
          have hB_le : stdDot bm Rb1 + ((m - k : ℤ) : ℝ) * stdDot bm Rb0 ≤
              (muW (m + 1) k : ℝ) * stdDot bm bm :=
            le_trans hB_bound (mul_le_mul_of_nonneg_right hE2_lt.le (stdDot_self_nonneg bm))
          by_cases hbm0 : bm = 0
          · have humne : um ≠ 0 := by
              intro hum0
              apply hzne
              rw [hz, hum0, hbm0]
              funext p; simp [embedPairZero, embedV0ToW]
            have hU_lt : pairDot um Ru1 + ((2 * m - k : ℤ) : ℝ) * pairDot um Ru0 <
                (muW (m + 1) k : ℝ) * pairDot um um := by
              rw [hrecW]
              by_cases hk_le : k ≤ m - 2
              · have h1 := ih.2 k hk1 hk_le um hum hum_g humne
                have h0' := mul_le_mul_of_nonneg_left hRu0_le hcoefW_pos.le
                linarith only [h1, h0']
              · have hkeq : k = m - 1 := by omega
                have hk0_lt : pairDot um Ru0 < (muW m (k - 1) : ℝ) * pairDot um um :=
                  ih.2 (k - 1) (by omega) (by omega) um hum hum_g humne
                have h0' := mul_lt_mul_of_pos_left hk0_lt hcoefW_pos
                linarith only [hRu1_le, h0']
            rw [hdot, hcoefW, hcoefB]
            have hB' := mul_le_mul_of_nonneg_left hB_le hcm_pos.le
            linarith only [hU_lt, hB']
          · have hbmpos : 0 < stdDot bm bm :=
              lt_of_le_of_ne (stdDot_self_nonneg bm) (Ne.symm (mt (stdDot_self_eq_zero_iff bm).mp hbm0))
            have hB_lt : stdDot bm Rb1 + ((m - k : ℤ) : ℝ) * stdDot bm Rb0 <
                (muW (m + 1) k : ℝ) * stdDot bm bm :=
              lt_of_le_of_lt hB_bound (mul_lt_mul_of_pos_right hE2_lt hbmpos)
            rw [hdot, hcoefW, hcoefB]
            have hB' := mul_lt_mul_of_pos_left hB_lt hcm_pos
            linarith only [hU_le, hB']
        exact lt_of_mul_lt_mul_right hmul_lt hzpos.le
    refine ⟨?_, ?_⟩
    · intro k hk u hu hug
      cases k with
      | zero => rw [R_hook_zero, evalRep_rhoPair_one]; simp [muW]
      | succ j =>
        exact rayleigh_le_of_eig_le S
          (evalRep (rhoPair (m + 1) (-1) (by norm_num)) (R_hook ℝ (m + 1) (j + 1)))
          (hT_pres (j + 1) hk) (hsym (j + 1)) (muW (m + 1) (j + 1) : ℝ)
          (fun μ v hv hv0 heig => (heig_core (j + 1) (by omega) hk μ v hv hv0 heig).1)
          u ⟨hu, hug⟩
    · intro k hk1 hk2 u hu hug hu0
      exact rayleigh_lt_of_eig_lt S
        (evalRep (rhoPair (m + 1) (-1) (by norm_num)) (R_hook ℝ (m + 1) k))
        (hT_pres k (by omega)) (hsym k) (muW (m + 1) k : ℝ)
        (fun μ v hv hv0 heig => (heig_core k hk1 (by omega) μ v hv hv0 heig).2 (by omega))
        u ⟨hu, hug⟩ hu0

/-- Simplicity of the `wVec n` eigenspace of every large hook `nu_{(a, 1^{n-a})}` (`3 ≤ a < n`) on `U_n`. -/
theorem hook_U_eigenspace_simple {n a : ℕ} (hn : 4 ≤ n) (ha3 : 3 ≤ a) (han : a < n)
    (v : PairVec n) (hvU : isInU v)
    (heig : A_op n 1 (by norm_num) (hookPartition n a (by omega) (by omega)) v =
      (muU n (n - a) : ℝ) • v) :
    ∃ c : ℝ, v = c • wVec n := by
  have hnu : nu ℝ (hookPartition n a (by omega) (by omega)) = R_hook ℝ n (n - a) :=
    nu_hook_eq_R_hook ℝ (by omega) (by omega)
  unfold A_op at heig
  rw [hnu] at heig
  have hwpos : 0 < pairDot (wVec n) (wVec n) :=
    lt_of_le_of_ne (pairDot_self_nonneg _) (Ne.symm (mt (pairDot_self_eq_zero_iff _).mp (wVec_ne_zero hn)))
  set c : ℝ := pairDot v (wVec n) / pairDot (wVec n) (wVec n)
  set u : PairVec n := v - c • wVec n
  have huU : isInU u := by
    intro i
    have hwU : isInU (wVec n) := projU_mem_U (by omega) (dVec n)
    have h1 := vertexSum_add 1 u (c • wVec n) i
    rw [sub_add_cancel, hvU i, vertexSum_smul, hwU i, mul_zero] at h1
    linarith
  have huw : pairDot u (wVec n) = 0 := by
    rw [pairDot_sub_left, pairDot_smul_left]
    have hw0 : pairDot (wVec n) (wVec n) ≠ 0 := hwpos.ne'
    dsimp only [c]; field_simp; ring
  have hueig : evalRep (rhoPair n 1 (by norm_num)) (R_hook ℝ n (n - a)) u = (muU n (n - a) : ℝ) • u := by
    dsimp only [u]
    rw [map_sub, map_smul, heig, hook_U_eig_wVec n hn (n - a) (by omega), smul_sub, smul_comm]
  have hu0 : u = 0 := by
    by_contra hne
    have hlt := (hook_U_orth_rayleigh_bounds n hn).2 (n - a) (by omega) (by omega) u huU huw hne
    rw [hueig, pairDot_smul_right] at hlt
    exact lt_irrefl _ hlt
  refine ⟨c, ?_⟩
  funext p
  have hp := congrFun hu0 p
  simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp ⊢
  linarith

/-- Simplicity of the `gVec n` eigenspace of every nontrivial hook `nu_{(a, 1^{n-a})}` (`2 ≤ a < n`) on `W_n`. -/
theorem hook_W_eigenspace_simple {n a : ℕ} (hn : 3 ≤ n) (ha2 : 2 ≤ a) (han : a < n)
    (v : PairVec n) (hvW : isInW v)
    (heig : A_op n (-1) (by norm_num) (hookPartition n a (by omega) (by omega)) v =
      (muW n (n - a) : ℝ) • v) :
    ∃ c : ℝ, v = c • gVec n := by
  have hnu : nu ℝ (hookPartition n a (by omega) (by omega)) = R_hook ℝ n (n - a) :=
    nu_hook_eq_R_hook ℝ ha2 (by omega)
  unfold A_op at heig
  rw [hnu] at heig
  have hgpos : 0 < pairDot (gVec n) (gVec n) :=
    lt_of_le_of_ne (pairDot_self_nonneg _) (Ne.symm (mt (pairDot_self_eq_zero_iff _).mp (gVec_ne_zero hn)))
  set c : ℝ := pairDot v (gVec n) / pairDot (gVec n) (gVec n)
  set u : PairVec n := v - c • gVec n
  have huW : isInW u := by
    intro i
    have hgW : isInW (gVec n) := projW_mem_W (by omega) (fVec n)
    have h1 := vertexSum_add (-1) u (c • gVec n) i
    rw [sub_add_cancel, hvW i, vertexSum_smul, hgW i, mul_zero] at h1
    linarith
  have hug : pairDot u (gVec n) = 0 := by
    rw [pairDot_sub_left, pairDot_smul_left]
    have hg0 : pairDot (gVec n) (gVec n) ≠ 0 := hgpos.ne'
    dsimp only [c]; field_simp; ring
  have hueig : evalRep (rhoPair n (-1) (by norm_num)) (R_hook ℝ n (n - a)) u = (muW n (n - a) : ℝ) • u := by
    dsimp only [u]
    rw [map_sub, map_smul, heig, hook_W_eig_gVec n hn (n - a) (by omega), smul_sub, smul_comm]
  have hu0 : u = 0 := by
    by_contra hne
    have hlt := (hook_W_orth_rayleigh_bounds n hn).2 (n - a) (by omega) (by omega) u huW hug hne
    rw [hueig, pairDot_smul_right] at hlt
    exact lt_irrefl _ hlt
  refine ⟨c, ?_⟩
  funext p
  have hp := congrFun hu0 p
  simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp ⊢
  linarith

end RSWShuffling
