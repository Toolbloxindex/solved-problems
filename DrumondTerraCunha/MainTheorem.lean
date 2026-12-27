module

public import DrumondTerraCunha.Lemma3
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Connected.Basic

@[expose] public section

open scoped BigOperators Matrix ComplexOrder Topology
open Matrix

namespace DrumondTerraCunha

/-!
# Main Theorem 1, Corollary 4 (GKSL), Proposition 5, and Non-Vacuity Witnesses

Complete end-to-end formalization of Drumond, Duarte, Terra Cunha & Nemes
(Phys. Rev. A 93, 022313, 2016, Conjecture 2):
- **Theorem 1 (`theorem_1_universality_of_ftd`, `theorem_1_no_ftd_iff_local_unitary`):**
  For any finite bipartite dimensions `dA, dB ≥ 2` and any continuous CPTP family
  `Λ : [0, ∞) → CPTP(dA, dB)` with `Λ 0 = id`, the following four conditions are
  equivalent:
  1. Every `Λ t` is a local unitary channel `X ↦ (U_A(t) ⊗ U_B(t)) X (U_A(t) ⊗ U_B(t))ᴴ`.
  2. Every `Λ t` preserves entanglement of all (mixed or pure) entangled states.
  3. No mixed-state finite-time disentanglement occurs on any nonempty open interval
     `(a, b)` with `0 < a < b`.
  4. No entangled state is mapped into `int(Sep)` at any `t > 0`.
- **Dimension-1 contrast (`theorem_1b_dim_one_separable`):**
  When `dA = 1` or `dB = 1`, every density operator is separable.
- **Corollary 4 (`corollary_4_gksl_characterization`):**
  For any time-homogeneous finite-dimensional GKSL semigroup `t ↦ exp(t L)` with
  Hermitian Hamiltonian `H` and jump operators `A_α`, no finite-time disentanglement
  occurs if and only if every `A_α` is a scalar multiple of `1` and
  `H = H_A ⊗ 1 + 1 ⊗ H_B` for Hermitian `H_A, H_B`.
- **Proposition 5 (`proposition_5_gksl_witness_identity`):**
  For equal local dimensions `dA = dB = d ≥ 2`, the `d^2` Weyl-translated maximally
  entangled witnesses `W_k` and boundary separable states `ρ_k` satisfy
  `IsBlockPositive W_k`, `IsSeparable ρ_k`, `trace(W_k ρ_k) = 0`, and
  `∑_k trace(W_k L(ρ_k)) = (2 (d^2 - 1))⁻¹ ∑_{α, k} ‖[W_k, A_α]‖_F^2`.
- **Non-vacuity checks (`nonvacuity_local_unitary_2x2`, `nonvacuity_depolarizing_ftd_2x2`):**
  Concrete `2 × 2` witnesses confirming both directions are non-vacuous.
-/

/-! ### 1. Main Theorem 1: Universality of Finite-Time Disentanglement -/

/-- Local unitary channel predicate (direct pointwise form). -/
def IsLocalUnitaryMap {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  ∃ (UA : Matrix.unitaryGroup (Fin dA) ℂ) (UB : Matrix.unitaryGroup (Fin dB) ℂ),
    ∀ X : Op dA dB, Φ X = matKron UA.1 UB.1 * X * (matKron UA.1 UB.1)ᴴ

/-- Continuous family consisting entirely of local unitary channels. -/
def IsLocalUnitaryFamily {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ∀ t : Set.Ici (0 : ℝ), IsLocalUnitaryMap (Λ t)

/-- A continuous family `Λ : [0, ∞) → (Op dA dB →ₗ[ℂ] Op dA dB)` consists entirely of
local unitary channels. -/
def IsLocalUnitaryDynamics {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ∀ t : Set.Ici (0 : ℝ), IsLocalUnitaryChannel (Λ t)

/-- Every map in the family preserves entanglement of all (pure or mixed) entangled states. -/
def PreservesEntanglement {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ∀ (t : Set.Ici (0 : ℝ)) (ρ : Op dA dB), IsEntangled ρ → IsEntangled (Λ t ρ)

/-- Absence of (mixed-state) finite-time disentanglement: no entangled density operator
becomes separable throughout any nonempty open interval `(a, b)` with `0 < a < b`. -/
def NoFiniteTimeDisentanglement {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ¬ ∃ (ρ : Op dA dB) (a b : ℝ),
      IsEntangled ρ ∧ 0 < a ∧ a < b ∧
      ∀ t : Set.Ici (0 : ℝ), a < t.1 → t.1 < b → IsSeparable (Λ t ρ)

/-- No entangled state is mapped into the interior of the separable states at any `t > 0`. -/
def NoEntangledIntoInterior {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ¬ ∃ (ρ : Op dA dB) (t : Set.Ici (0 : ℝ)),
      IsEntangled ρ ∧ 0 < t.1 ∧ IsInteriorSeparable (Λ t ρ)

/-- **Theorem 1 (Universality of finite-time disentanglement):**
For all finite bipartite dimensions `dA, dB ≥ 2` and every continuous CPTP family
`Λ : [0, ∞) → CPTP(dA, dB)` starting at `Λ 0 = id`, the four conditions
`IsLocalUnitaryDynamics`, `PreservesEntanglement`, `NoFiniteTimeDisentanglement`,
and `NoEntangledIntoInterior` are pairwise equivalent. -/
theorem theorem_1_universality_of_ftd {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB))
    (hCont : ∀ X : Op dA dB, Continuous fun t => Λ t X)
    (hCPTP : ∀ t : Set.Ici (0 : ℝ), IsCPTP (Λ t))
    (hInit : Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id) :
    (IsLocalUnitaryDynamics Λ ↔ PreservesEntanglement Λ) ∧
    (PreservesEntanglement Λ ↔ NoFiniteTimeDisentanglement Λ) ∧
    (NoFiniteTimeDisentanglement Λ ↔ NoEntangledIntoInterior Λ) := by
  have h12 : IsLocalUnitaryDynamics Λ → PreservesEntanglement Λ := by
    intro hLoc t ρ hρ
    exact (hLoc t).preserves_entangled hρ
  have h23 : PreservesEntanglement Λ → NoFiniteTimeDisentanglement Λ := by
    intro hPres ⟨ρ, a, b, hρ, ha, hab, hSep⟩
    let tMid : Set.Ici (0 : ℝ) := ⟨(a + b) / 2, Set.mem_Ici.mpr (by linarith)⟩
    have hEnt := hPres tMid ρ hρ
    have hS := hSep tMid (by dsimp [tMid]; linarith) (by dsimp [tMid]; linarith)
    exact hEnt.2 hS.2
  have h34 : NoFiniteTimeDisentanglement Λ → NoEntangledIntoInterior Λ := by
    intro hNoFTD ⟨ρ, t₀, hρ, ht₀pos, hInt⟩
    -- Build continuous trajectory `γ : Set.Ici 0 → TraceOneHerm dA dB`
    have hHerm : ∀ t : Set.Ici (0 : ℝ), (Λ t ρ).IsHermitian := fun t =>
      ((hCPTP t).preserves_densityOp hρ.1).1.isHermitian
    have hTr : ∀ t : Set.Ici (0 : ℝ), (Λ t ρ).trace = 1 := fun t =>
      ((hCPTP t).preserves_densityOp hρ.1).2
    let γ : Set.Ici (0 : ℝ) → TraceOneHerm dA dB := fun t => ⟨⟨Λ t ρ, hHerm t⟩, hTr t⟩
    have hγCont : Continuous γ :=
      Continuous.subtype_mk (Continuous.subtype_mk (hCont ρ) _) _
    have ht0Mem : γ t₀ ∈ interior (sepStatesSet dA dB) := by
      rcases hInt with ⟨hH, hT, hMem⟩
      exact hMem
    have hOpen : IsOpen (γ ⁻¹' interior (sepStatesSet dA dB)) :=
      isOpen_interior.preimage hγCont
    have hNhds : γ ⁻¹' interior (sepStatesSet dA dB) ∈ 𝓝 t₀ := hOpen.mem_nhds ht0Mem
    rw [Metric.mem_nhds_iff] at hNhds
    rcases hNhds with ⟨δ, hδ, hBall⟩
    let a : ℝ := max (t₀.1 / 2) (t₀.1 - δ / 2)
    let b : ℝ := t₀.1 + δ / 2
    have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hab : a < b := by
      dsimp only [a, b]
      apply max_lt <;> linarith
    refine hNoFTD ⟨ρ, a, b, hρ, ha_pos, hab, ?_⟩
    intro t hat htb
    have hDist : dist t t₀ < δ := by
      change dist t.1 t₀.1 < δ
      rw [Real.dist_eq, abs_lt]
      have ha2 : t₀.1 - δ / 2 ≤ a := le_max_right _ _
      dsimp only [b] at htb
      constructor <;> linarith
    have hMem : γ t ∈ interior (sepStatesSet dA dB) := hBall hDist
    have hCone : IsSeparableCone (Λ t ρ) := interior_subset (s := sepStatesSet dA dB) hMem
    exact ⟨(hCPTP t).preserves_densityOp hρ.1, hCone⟩
  have h41 : NoEntangledIntoInterior Λ → IsLocalUnitaryDynamics Λ := by
    intro hNoInt
    have hContM : Continuous fun t : Set.Ici (0 : ℝ) => superOpMatrix (Λ t) :=
      (continuous_superOpMatrix_iff Λ).mp hCont
    let S : Set (Set.Ici (0 : ℝ)) := { t | IsLocalUnitaryChannel (Λ t) }
    have h0Mem : (⟨0, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ S := by
      change IsLocalUnitaryChannel (Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩)
      rw [hInit]
      exact IsLocalUnitaryChannel.id
    have hSclosed : IsClosed S := by
      have hPre : S = (fun t => superOpMatrix (Λ t)) ⁻¹'
          { M : SuperOp dA dB | IsLocalUnitaryChannel (superOpOfMatrix M) } := by
        ext t
        simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, superOpOfMatrix_superOpMatrix]
      rw [hPre]
      exact (localUnitarySuperOpSet_isClosed dA dB).preimage hContM
    obtain ⟨U, hUopen, h1U, hRigid⟩ := lemma_3_rigidity_near_id hA hB
    have hSopen : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      intro t₀ ht₀
      obtain ⟨Ψ, hΨloc, hΨΛ, hΛΨ⟩ := ht₀.exists_inv
      let f : Set.Ici (0 : ℝ) → SuperOp dA dB := fun t => superOpMatrix (Λ t ∘ₗ Ψ)
      have hfCont : Continuous f := by
        have hEq : f = fun t => superOpMatrix (Λ t) * superOpMatrix Ψ := by
          funext t; exact superOpMatrix_comp (Λ t) Ψ
        rw [hEq]
        exact hContM.mul continuous_const
      have hft0 : f t₀ ∈ U := by
        change superOpMatrix (Λ t₀ ∘ₗ Ψ) ∈ U
        rw [hΛΨ, superOpMatrix_id]
        exact h1U
      refine ⟨f ⁻¹' U, ?_, hUopen.preimage hfCont, hft0⟩
      intro t htU
      by_cases ht0 : t.1 = 0
      · have heq : t = ⟨0, Set.mem_Ici.mpr le_rfl⟩ := Subtype.ext ht0
        rw [heq]; exact h0Mem
      · have htpos : 0 < t.1 := lt_of_le_of_ne t.2 (Ne.symm ht0)
        have hΦ_cptp : IsCPTP (Λ t ∘ₗ Ψ) := (hCPTP t).comp (IsCPTP.of_localUnitary hΨloc)
        have hΦ_noInt : ∀ ρ : Op dA dB, IsEntangled ρ → ¬ IsInteriorSeparable ((Λ t ∘ₗ Ψ) ρ) := by
          intro ρ hρ hInt
          exact hNoInt ⟨Ψ ρ, t, hΨloc.preserves_entangled hρ, htpos, hInt⟩
        have hΦ_loc : IsLocalUnitaryChannel (Λ t ∘ₗ Ψ) :=
          hRigid (Λ t ∘ₗ Ψ) hΦ_cptp htU hΦ_noInt
        have hΛt_eq : Λ t = (Λ t ∘ₗ Ψ) ∘ₗ Λ t₀ := by
          rw [LinearMap.comp_assoc, hΨΛ, LinearMap.comp_id]
        change IsLocalUnitaryChannel (Λ t)
        rw [hΛt_eq]
        exact hΦ_loc.comp ht₀
    have hPreconn : PreconnectedSpace (Set.Ici (0 : ℝ)) :=
      Subtype.preconnectedSpace (convex_Ici (0 : ℝ)).isPreconnected
    have hUniv : S = Set.univ := IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩, h0Mem⟩
    intro t
    have : t ∈ S := hUniv.symm ▸ Set.mem_univ t
    exact this
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
    ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

/-- Direct headline equivalence of Theorem 1:
no finite-time disentanglement holds if and only if every `Λ t` is a local unitary channel. -/
theorem theorem_1_no_ftd_iff_local_unitary {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB))
    (hCont : ∀ X : Op dA dB, Continuous fun t => Λ t X)
    (hCPTP : ∀ t : Set.Ici (0 : ℝ), IsCPTP (Λ t))
    (hInit : Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id) :
    NoFiniteTimeDisentanglement Λ ↔ IsLocalUnitaryDynamics Λ := by
  have h := theorem_1_universality_of_ftd hA hB Λ hCont hCPTP hInit
  exact h.2.1.symm.trans h.1.symm

/-- Dimension-1 contrast: when `dA = 1` or `dB = 1`, every density operator is separable. -/
theorem theorem_1b_dim_one_separable {dA dB : ℕ} (h : dA = 1 ∨ dB = 1)
    {ρ : Op dA dB} (hρ : IsDensityOp ρ) : IsSeparable ρ := by
  refine ⟨hρ, ?_⟩
  rw [psd_spectral_sum hρ.1]
  refine isSeparableCone_sum Finset.univ fun k _ => ?_
  refine isSeparableCone_smul (hρ.1.eigenvalues_nonneg k) ?_
  let v : Bip dA dB → ℂ := ⇑(hρ.1.1.eigenvectorBasis k)
  rcases h with rfl | rfl
  · have hv : v = vecKron (fun _ : Fin 1 => (1 : ℂ)) (fun j : Fin dB => v (0, j)) := by
      ext ⟨i, j⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simp [vecKron]
    change IsSeparableCone (projVec v)
    rw [hv]
    exact isSeparableCone_projVec_kron _ _
  · have hv : v = vecKron (fun i : Fin dA => v (i, 0)) (fun _ : Fin 1 => (1 : ℂ)) := by
      ext ⟨i, j⟩
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj; simp [vecKron]
    change IsSeparableCone (projVec v)
    rw [hv]
    exact isSeparableCone_projVec_kron _ _

/-! ### 2. Matrix Exponential Bounds and GKSL Semigroups -/

section MatrixExpHelpers

/-- Elementary norm bound on `exp X - (1 + X)` in any complete normed `ℂ`-algebra. -/
private lemma norm_exp_sub_one_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (X : A) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hSumm : Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℂ) X
  have hSplit := hSumm.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hSplit
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Nat.factorial_one, pow_one] at hSplit
  have hDiff : NormedSpace.exp X - (1 + X) =
      ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    rw [← hSplit]
    abel
  rw [hDiff]
  have hBoundTerm : ∀ k : ℕ,
      ‖(((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖ ≤
        ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hPow : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_le' X (Nat.succ_pos _)
    have hFac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
    have hFacPos : (0 : ℝ) < (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos k
    have hInv : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ hFacPos hFac
    calc ((k + 2).factorial : ℝ)⁻¹ * ‖X ^ (k + 2)‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) :=
          mul_le_mul hInv hPow (norm_nonneg _) (inv_nonneg.mpr (le_of_lt hFacPos))
      _ = ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := by
          rw [pow_add, div_eq_mul_inv]; ring
  have hSummR : Summable fun k : ℕ => ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖X‖).mul_left (‖X‖ ^ 2)
  calc ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖ :=
        norm_tsum_le_tsum_norm (hSummR.of_nonneg_of_le (fun _ => norm_nonneg _) hBoundTerm)
    _ ≤ ∑' k : ℕ, ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) :=
        Summable.tsum_le_tsum hBoundTerm
          (hSummR.of_nonneg_of_le (fun _ => norm_nonneg _) hBoundTerm) hSummR
    _ = ‖X‖ ^ 2 * ∑' k : ℕ, ‖X‖ ^ k / (k.factorial : ℝ) := tsum_mul_left
    _ = ‖X‖ ^ 2 * Real.exp ‖X‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Entrywise bound from the `l^∞` operator norm on `Matrix ι ι ℂ`. -/
private lemma norm_entry_le_linfty_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (p q : ι) :
    ‖M p q‖ ≤ (open scoped Matrix.Norms.Operator in ‖M‖) := by
  open scoped Matrix.Norms.Operator in
  have hRow : ‖M p q‖ ≤ ∑ j : ι, ‖M p j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (M p j)) (Finset.mem_univ q)
  have hSup : ∑ j : ι, ‖M p j‖ ≤ ((Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ : NNReal) : ℝ) := by
    have h1 : (∑ j : ι, ‖M p j‖₊ : NNReal) ≤ Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ :=
      Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ p)
    have h2 : (∑ j : ι, ‖M p j‖) = ((∑ j : ι, ‖M p j‖₊ : NNReal) : ℝ) := by
      simp [NNReal.coe_sum]
    rw [h2]
    exact_mod_cast h1
  rw [Matrix.linfty_opNorm_def]
  exact hRow.trans hSup

/-- Convergence in `l^∞` operator norm implies convergence in the standard `Pi` topology
on `Matrix ι ι ℂ`. -/
private lemma tendsto_of_linfty_opNorm_sub_tendsto_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {F : Filter α} {f : α → Matrix ι ι ℂ} {L : Matrix ι ι ℂ}
    (h : Filter.Tendsto (fun a => (open scoped Matrix.Norms.Operator in ‖f a - L‖)) F (𝓝 0)) :
    Filter.Tendsto f F (𝓝 L) := by
  refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun a => norm_nonneg _) (fun a => ?_) h
  simpa [Matrix.sub_apply] using norm_entry_le_linfty_opNorm (f a - L) p q

/-- The matrix exponential power series is summable in the standard `Pi` topology on `Matrix ι ι ℂ`. -/
private lemma matrix_expSeries_summable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) • M ^ n := by
  change Summable fun n : ℕ => fun p q => ((n.factorial : ℂ)⁻¹) * (M ^ n) p q
  rw [Pi.summable]; intro p
  rw [Pi.summable]; intro q
  let R : ℝ := max 1 (open scoped Matrix.Norms.Operator in ‖M‖)
  have hRM : (open scoped Matrix.Norms.Operator in ‖M‖) ≤ R := le_max_right _ _
  have hSummR : Summable fun n : ℕ => R ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial R
  refine Summable.of_norm_bounded hSummR fun n => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc ‖(M ^ n) p q‖
      ≤ (open scoped Matrix.Norms.Operator in ‖M ^ n‖) := norm_entry_le_linfty_opNorm (M ^ n) p q
    _ ≤ R ^ n := by
      open scoped Matrix.Norms.Operator in
      cases n with
      | zero =>
        rw [pow_zero, pow_zero]
        by_cases hne : Nonempty ι
        · have : Nonempty ι := hne
          exact le_of_eq norm_one
        · rw [not_nonempty_iff] at hne
          have h0 : (1 : Matrix ι ι ℂ) = 0 := Subsingleton.elim _ _
          rw [h0, norm_zero]; norm_num
      | succ k =>
        exact (norm_pow_le' M (Nat.succ_pos k)).trans
          (pow_le_pow_left₀ (norm_nonneg M) hRM _)

/-- `t ↦ NormedSpace.exp ((t : ℂ) • M)` is continuous in the standard matrix topology. -/
private lemma continuous_matrix_exp_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    Continuous fun t : ℝ => NormedSpace.exp ((t : ℂ) • M) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hOp : Filter.Tendsto
      (fun t : ℝ => (open scoped Matrix.Norms.Operator in
        ‖NormedSpace.exp ((t : ℂ) • M) - NormedSpace.exp ((t₀ : ℂ) • M)‖))
      (𝓝 t₀) (𝓝 0) := by
    open scoped Matrix.Norms.Operator in
    have hCont : Continuous fun t : ℝ => NormedSpace.exp ((t : ℂ) • M) :=
      NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hCont.continuousAt)
  exact tendsto_of_linfty_opNorm_sub_tendsto_zero hOp

/-- Right-hand derivative of `t ↦ exp ((t : ℂ) • M)` at `t = 0` in the standard matrix topology. -/
private lemma tendsto_matrix_exp_deriv_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    Filter.Tendsto
      (fun t : ℝ => ((t : ℂ)⁻¹) • (NormedSpace.exp ((t : ℂ) • M) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 M) := by
  refine tendsto_of_linfty_opNorm_sub_tendsto_zero ?_
  open scoped Matrix.Norms.Operator in
  have hBound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖((t : ℂ)⁻¹) • (NormedSpace.exp ((t : ℂ) • M) - 1) - M‖ ≤
        t * ‖M‖ ^ 2 * Real.exp (t * ‖M‖) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    have hEq : ((t : ℂ)⁻¹) • (NormedSpace.exp ((t : ℂ) • M) - 1) - M =
        ((t : ℂ)⁻¹) • (NormedSpace.exp ((t : ℂ) • M) - (1 + (t : ℂ) • M)) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ htc, one_smul]
      abel
    rw [hEq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]
    have hRem := norm_exp_sub_one_sub_le ((t : ℂ) • M)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)] at hRem
    calc t⁻¹ * ‖NormedSpace.exp ((t : ℂ) • M) - (1 + (t : ℂ) • M)‖
        ≤ t⁻¹ * ((t * ‖M‖) ^ 2 * Real.exp (t * ‖M‖)) :=
          mul_le_mul_of_nonneg_left hRem (inv_nonneg.mpr (le_of_lt ht))
      _ = t * ‖M‖ ^ 2 * Real.exp (t * ‖M‖) := by
          have htne : t ≠ 0 := ne_of_gt ht
          field_simp [htne]
  have hLim0 : Filter.Tendsto (fun t : ℝ => t * ‖M‖ ^ 2 * Real.exp (t * ‖M‖))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hCont : Continuous fun t : ℝ => t * ‖M‖ ^ 2 * Real.exp (t * ‖M‖) :=
      (continuous_id.mul continuous_const).mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    have h0 : (0 : ℝ) * ‖M‖ ^ 2 * Real.exp ((0 : ℝ) * ‖M‖) = 0 := by simp
    exact (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [h0])
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hBound hLim0

/-- Telescoping noncommutative power difference identity in any ring:
`B^n - A^n = ∑ k < n, B^k * (B - A) * A^(n - 1 - k)`. -/
private lemma pow_sub_pow_telescope {R : Type*} [Ring R] (B A : R) :
    ∀ n : ℕ, B ^ n - A ^ n =
      ∑ k ∈ Finset.range n, B ^ k * (B - A) * A ^ (n - 1 - k) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hLast : B ^ m * (B - A) * A ^ (m + 1 - 1 - m) = B ^ (m + 1) - B ^ m * A := by
      simp [pow_succ, mul_sub]
    have hInit :
        ∑ k ∈ Finset.range m, B ^ k * (B - A) * A ^ (m + 1 - 1 - k) =
        (∑ k ∈ Finset.range m, B ^ k * (B - A) * A ^ (m - 1 - k)) * A := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hExp : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
      rw [hExp, pow_succ, ← mul_assoc]
    rw [hLast, hInit, ← ih, sub_mul, ← pow_succ]
    abel

end MatrixExpHelpers

/-! ### 3. Corollary 4: GKSL Master Equation Characterization -/

/-- Partial trace over subsystem `B`: `Tr_B(X) ∈ M_{dA}(ℂ)`. -/
def partialTraceB {dA dB : ℕ} (X : Op dA dB) : Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun i k => ∑ j : Fin dB, X (i, j) (k, j)

/-- Partial trace over subsystem `A`: `Tr_A(X) ∈ M_{dB}(ℂ)`. -/
def partialTraceA {dA dB : ℕ} (X : Op dA dB) : Matrix (Fin dB) (Fin dB) ℂ :=
  Matrix.of fun j l => ∑ i : Fin dA, X (i, j) (i, l)

lemma partialTraceB_matKron {dA dB : ℕ}
    (X : Matrix (Fin dA) (Fin dA) ℂ) (Y : Matrix (Fin dB) (Fin dB) ℂ) :
    partialTraceB (matKron X Y) = Y.trace • X := by
  ext i k
  simp only [partialTraceB, matKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma partialTraceA_matKron {dA dB : ℕ}
    (X : Matrix (Fin dA) (Fin dA) ℂ) (Y : Matrix (Fin dB) (Fin dB) ℂ) :
    partialTraceA (matKron X Y) = X.trace • Y := by
  ext j l
  simp only [partialTraceA, matKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Finset.sum_mul]

lemma partialTraceB_isHermitian {dA dB : ℕ} {X : Op dA dB} (hX : X.IsHermitian) :
    (partialTraceB X).IsHermitian := by
  ext i k
  simp only [Matrix.conjTranspose_apply, partialTraceB, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrFun (congrFun hX.eq (i, j)) (k, j)
  simpa [Matrix.conjTranspose_apply] using h

lemma partialTraceA_isHermitian {dA dB : ℕ} {X : Op dA dB} (hX : X.IsHermitian) :
    (partialTraceA X).IsHermitian := by
  ext j l
  simp only [Matrix.conjTranspose_apply, partialTraceA, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (congrFun hX.eq (i, j)) (i, l)
  simpa [Matrix.conjTranspose_apply] using h

/-- Time-homogeneous GKSL (Lindblad) generator on `Op dA dB` with Hamiltonian `H`
and jump operators `A : Fin m → Op dA dB`. -/
noncomputable def gkslGenerator {dA dB m : ℕ} (H : Op dA dB) (A : Fin m → Op dA dB) :
    Op dA dB →ₗ[ℂ] Op dA dB where
  toFun X :=
    (-Complex.I) • (H * X - X * H) +
    ∑ α : Fin m, (A α * X * (A α)ᴴ - ((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α)))
  map_add' X Y :=
    Eq.trans
      (congrArg₂ (· + ·)
        (Eq.trans
          (congrArg ((-Complex.I) • ·)
            (Eq.trans
              (congrArg₂ (· - ·) (mul_add H X Y) (add_mul X Y H))
              (sub_add_sub_comm (H * X) (X * H) (H * Y) (Y * H)).symm))
          (smul_add (-Complex.I) (H * X - X * H) (H * Y - Y * H)))
        (Eq.trans
          (Finset.sum_congr rfl fun α _ =>
            Eq.trans
              (congrArg₂ (· - ·)
                (Eq.trans
                  (congrArg (· * (A α)ᴴ) (mul_add (A α) X Y))
                  (add_mul (A α * X) (A α * Y) (A α)ᴴ))
                (Eq.trans
                  (congrArg (((((2 : ℕ) : ℂ))⁻¹) • ·)
                    (Eq.trans
                      (congrArg₂ (· + ·)
                        (mul_add ((A α)ᴴ * A α) X Y)
                        (add_mul X Y ((A α)ᴴ * A α)))
                      (add_add_add_comm ((A α)ᴴ * A α * X) ((A α)ᴴ * A α * Y)
                        (X * ((A α)ᴴ * A α)) (Y * ((A α)ᴴ * A α)))))
                  (smul_add ((((2 : ℕ) : ℂ))⁻¹)
                    ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α))
                    ((A α)ᴴ * A α * Y + Y * ((A α)ᴴ * A α)))))
              (sub_add_sub_comm
                (A α * X * (A α)ᴴ)
                (((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α)))
                (A α * Y * (A α)ᴴ)
                (((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * Y + Y * ((A α)ᴴ * A α)))).symm)
          Finset.sum_add_distrib))
      (add_add_add_comm
        ((-Complex.I) • (H * X - X * H))
        ((-Complex.I) • (H * Y - Y * H))
        (∑ α : Fin m, (A α * X * (A α)ᴴ - ((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α))))
        (∑ α : Fin m, (A α * Y * (A α)ᴴ - ((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * Y + Y * ((A α)ᴴ * A α)))))
  map_smul' c X :=
    Eq.trans
      (congrArg₂ (· + ·)
        (Eq.trans
          (congrArg ((-Complex.I) • ·)
            (Eq.trans
              (congrArg₂ (· - ·) (mul_smul_comm c H X) (smul_mul_assoc c X H))
              (smul_sub c (H * X) (X * H)).symm))
          (smul_comm (-Complex.I) c (H * X - X * H)))
        (Eq.trans
          (Finset.sum_congr rfl fun α _ =>
            Eq.trans
              (congrArg₂ (· - ·)
                (Eq.trans
                  (congrArg (· * (A α)ᴴ) (mul_smul_comm c (A α) X))
                  (smul_mul_assoc c (A α * X) (A α)ᴴ))
                (Eq.trans
                  (congrArg (((((2 : ℕ) : ℂ))⁻¹) • ·)
                    (Eq.trans
                      (congrArg₂ (· + ·)
                        (mul_smul_comm c ((A α)ᴴ * A α) X)
                        (smul_mul_assoc c X ((A α)ᴴ * A α)))
                      (smul_add c ((A α)ᴴ * A α * X) (X * ((A α)ᴴ * A α))).symm))
                  (smul_comm ((((2 : ℕ) : ℂ))⁻¹) c ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α)))))
              (smul_sub c (A α * X * (A α)ᴴ)
                (((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α)))).symm)
          (Finset.smul_sum).symm))
      (smul_add c
        ((-Complex.I) • (H * X - X * H))
        (∑ α : Fin m, (A α * X * (A α)ᴴ - ((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α))))).symm

/-- The dynamical semigroup `t ↦ exp(t L)` generated by `gkslGenerator H A`. -/
noncomputable def gkslSemigroup {dA dB m : ℕ} (H : Op dA dB) (A : Fin m → Op dA dB) :
    Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB) :=
  fun t => superOpOfMatrix (NormedSpace.exp ((t.1 : ℂ) • superOpMatrix (gkslGenerator H A)))

lemma gkslSemigroup_zero {dA dB m : ℕ} (H : Op dA dB) (A : Fin m → Op dA dB) :
    gkslSemigroup H A ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id := by
  simp [gkslSemigroup, NormedSpace.exp_zero, superOpOfMatrix_one]

lemma gkslSemigroup_continuous {dA dB m : ℕ} (H : Op dA dB) (A : Fin m → Op dA dB) :
    ∀ X : Op dA dB, Continuous fun t : Set.Ici (0 : ℝ) => gkslSemigroup H A t X := by
  intro X
  exact (continuous_superOpOfMatrix_apply X).comp
    ((continuous_matrix_exp_real (superOpMatrix (gkslGenerator H A))).comp continuous_subtypeVal)

/-- Every GKSL generator is trace-annihilating: `trace(L(X)) = 0` for all `X`. -/
lemma gkslGenerator_trace {dA dB m : ℕ} (H : Op dA dB) (A : Fin m → Op dA dB) (X : Op dA dB) :
    (gkslGenerator H A X).trace = 0 := by
  simp only [gkslGenerator, Nat.cast_ofNat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_sum, smul_eq_mul]
  have hH : (H * X).trace - (X * H).trace = 0 := by
    rw [Matrix.trace_mul_comm H X, sub_self]
  have hDiss : ∑ α : Fin m,
      ((A α * X * (A α)ᴴ).trace - (2 : ℂ)⁻¹ * (((A α)ᴴ * A α * X).trace + (X * ((A α)ᴴ * A α)).trace)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have h1 : (A α * X * (A α)ᴴ).trace = ((A α)ᴴ * A α * X).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have h2 : (X * ((A α)ᴴ * A α)).trace = ((A α)ᴴ * A α * X).trace :=
      Matrix.trace_mul_comm _ _
    rw [h1, h2]
    ring
  rw [hH, hDiss]
  ring

/-- Left and right multiplication superoperators `X ↦ K * X` and `X ↦ X * K`. -/
def leftMulSuper {dA dB : ℕ} (K : Op dA dB) : Op dA dB →ₗ[ℂ] Op dA dB where
  toFun X := K * X
  map_add' X Y := Matrix.mul_add _ _ _
  map_smul' c X := by simp

def rightMulSuper {dA dB : ℕ} (K : Op dA dB) : Op dA dB →ₗ[ℂ] Op dA dB where
  toFun X := X * K
  map_add' X Y := Matrix.add_mul _ _ _
  map_smul' c X := by simp

private lemma superOpMatrix_leftMulSuper_pow {dA dB : ℕ} (K : Op dA dB) :
    ∀ n : ℕ, (superOpMatrix (leftMulSuper K)) ^ n = superOpMatrix (leftMulSuper (K ^ n)) := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← superOpMatrix_id]
    congr 1; ext X p q; simp [leftMulSuper]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, ← superOpMatrix_comp]
    congr 1; ext X p q
    simp only [LinearMap.comp_apply, leftMulSuper, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]

private lemma superOpMatrix_rightMulSuper_pow {dA dB : ℕ} (K : Op dA dB) :
    ∀ n : ℕ, (superOpMatrix (rightMulSuper K)) ^ n = superOpMatrix (rightMulSuper (K ^ n)) := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← superOpMatrix_id]
    congr 1; ext X p q; simp [rightMulSuper]
  | succ m ih =>
    rw [pow_succ, pow_succ', ih, ← superOpMatrix_comp]
    congr 1; ext X p q
    simp only [LinearMap.comp_apply, rightMulSuper, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]

private lemma exp_superOpMatrix_leftMulSuper {dA dB : ℕ} (K : Op dA dB) :
    NormedSpace.exp (superOpMatrix (leftMulSuper K)) =
      superOpMatrix (leftMulSuper (NormedSpace.exp K)) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  have hCont : Continuous fun A : Op dA dB => superOpMatrix (leftMulSuper A) := by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    change Continuous fun A : Op dA dB => (A * Matrix.single q.1 q.2 (1 : ℂ)) p.1 p.2
    refine continuous_finsetSum _ fun r _ => ?_
    have hE : Continuous fun A : Op dA dB => A p.1 r :=
      (continuous_apply r).comp (continuous_apply p.1)
    exact hE.mul continuous_const
  have hSumm : Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) • K ^ n :=
    matrix_expSeries_summable K
  have hLin : ∀ (n : ℕ),
      ((n.factorial : ℂ)⁻¹) • (superOpMatrix (leftMulSuper K)) ^ n =
      superOpMatrix (leftMulSuper (((n.factorial : ℂ)⁻¹) • K ^ n)) := fun n => by
    rw [superOpMatrix_leftMulSuper_pow, ← superOpMatrix_smul]
    congr 1; ext X p q; simp [leftMulSuper]
  simp_rw [hLin]
  let φ : Op dA dB →ₗ[ℂ] SuperOp dA dB :=
    { toFun := fun A => superOpMatrix (leftMulSuper A)
      map_add' := fun A B => by
        rw [← superOpMatrix_add]; congr 1; ext X p q; simp [leftMulSuper, Matrix.add_mul]
      map_smul' := fun c A => by
        rw [RingHom.id_apply, ← superOpMatrix_smul]; congr 1; ext X p q; simp [leftMulSuper] }
  have hMap := ContinuousLinearMap.map_tsum ⟨φ, hCont⟩ hSumm
  exact hMap.symm

private lemma exp_superOpMatrix_rightMulSuper {dA dB : ℕ} (K : Op dA dB) :
    NormedSpace.exp (superOpMatrix (rightMulSuper K)) =
      superOpMatrix (rightMulSuper (NormedSpace.exp K)) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  have hCont : Continuous fun A : Op dA dB => superOpMatrix (rightMulSuper A) := by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    change Continuous fun A : Op dA dB => (Matrix.single q.1 q.2 (1 : ℂ) * A) p.1 p.2
    refine continuous_finsetSum _ fun r _ => ?_
    have hE : Continuous fun A : Op dA dB => A r p.2 :=
      (continuous_apply p.2).comp (continuous_apply r)
    exact continuous_const.mul hE
  have hSumm : Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) • K ^ n :=
    matrix_expSeries_summable K
  have hLin : ∀ (n : ℕ),
      ((n.factorial : ℂ)⁻¹) • (superOpMatrix (rightMulSuper K)) ^ n =
      superOpMatrix (rightMulSuper (((n.factorial : ℂ)⁻¹) • K ^ n)) := fun n => by
    rw [superOpMatrix_rightMulSuper_pow, ← superOpMatrix_smul]
    congr 1; ext X p q; simp [rightMulSuper]
  simp_rw [hLin]
  let φ : Op dA dB →ₗ[ℂ] SuperOp dA dB :=
    { toFun := fun A => superOpMatrix (rightMulSuper A)
      map_add' := fun A B => by
        rw [← superOpMatrix_add]; congr 1; ext X p q; simp [rightMulSuper, Matrix.mul_add]
      map_smul' := fun c A => by
        rw [RingHom.id_apply, ← superOpMatrix_smul]; congr 1; ext X p q; simp [rightMulSuper] }
  have hMap := ContinuousLinearMap.map_tsum ⟨φ, hCont⟩ hSumm
  exact hMap.symm

/-- Every time-homogeneous GKSL semigroup with Hermitian Hamiltonian is CPTP for all `t ≥ 0`. -/
theorem gkslSemigroup_isCPTP {dA dB m : ℕ} {H : Op dA dB} (hH : H.IsHermitian)
    (A : Fin m → Op dA dB) (t : Set.Ici (0 : ℝ)) :
    IsCPTP (gkslSemigroup H A t) := by
  let L := gkslGenerator H A
  let ML : SuperOp dA dB := superOpMatrix L
  -- Split `L = Φ + Ψ` where `Φ(X) = ∑ α, A α * X * (A α)ᴴ` is CP and `Ψ(X) = K X + X Kᴴ`
  let Φ : Op dA dB →ₗ[ℂ] Op dA dB := ∑ α : Fin m, conjMap (A α)
  let K : Op dA dB := (-Complex.I) • H - ((2 : ℂ)⁻¹) • ∑ α : Fin m, (A α)ᴴ * A α
  let Ψ : Op dA dB →ₗ[ℂ] Op dA dB := leftMulSuper K + rightMulSuper Kᴴ
  have hKH : Kᴴ = Complex.I • H - ((2 : ℂ)⁻¹) • ∑ α : Fin m, (A α)ᴴ * A α := by
    dsimp only [K]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hH.eq, Matrix.conjTranspose_sum]
    have hTerm : ∀ α : Fin m, ((A α)ᴴ * A α)ᴴ = (A α)ᴴ * A α := fun α => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp_rw [hTerm]
    simp [Complex.conj_I]
  have hL_split : L = Φ + Ψ := by
    refine LinearMap.ext fun X => ?_
    simp only [L, gkslGenerator, Nat.cast_ofNat, Φ, Ψ, leftMulSuper, rightMulSuper, conjMap,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk, K, hKH]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_add, neg_smul, Matrix.neg_mul]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hΦ_CP : IsCompletelyPositive Φ :=
    IsCompletelyPositive.sum Finset.univ fun α _ => IsCompletelyPositive.conjMap (A α)
  -- `exp(s • superOpMatrix Ψ) = superOpMatrix (conjMap (exp (s • K)))` is CP for all `s : ℝ`!
  have hExpΨ_CP : ∀ s : ℝ,
      IsCompletelyPositive (superOpOfMatrix (NormedSpace.exp ((s : ℂ) • superOpMatrix Ψ))) := by
    intro s
    have hComm : Commute ((s : ℂ) • superOpMatrix (leftMulSuper K))
        ((s : ℂ) • superOpMatrix (rightMulSuper Kᴴ)) := by
      change ((s : ℂ) • superOpMatrix (leftMulSuper K)) * ((s : ℂ) • superOpMatrix (rightMulSuper Kᴴ)) =
        ((s : ℂ) • superOpMatrix (rightMulSuper Kᴴ)) * ((s : ℂ) • superOpMatrix (leftMulSuper K))
      have hLR : leftMulSuper K ∘ₗ rightMulSuper Kᴴ = rightMulSuper Kᴴ ∘ₗ leftMulSuper K := by
        ext X p q
        simp only [LinearMap.comp_apply, leftMulSuper, rightMulSuper, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.mul_assoc]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        ← superOpMatrix_comp, ← superOpMatrix_comp, hLR]
    have hSplitΨ : (s : ℂ) • superOpMatrix Ψ =
        superOpMatrix (leftMulSuper ((s : ℂ) • K)) +
        superOpMatrix (rightMulSuper ((s : ℂ) • Kᴴ)) := by
      have h1 : superOpMatrix Ψ = superOpMatrix (leftMulSuper K) + superOpMatrix (rightMulSuper Kᴴ) :=
        superOpMatrix_add _ _
      rw [h1, smul_add, ← superOpMatrix_smul, ← superOpMatrix_smul]
      congr 1
      · congr 1; ext X p q; simp [leftMulSuper]
      · congr 1; ext X p q; simp [rightMulSuper]
    have hComm' : Commute (superOpMatrix (leftMulSuper ((s : ℂ) • K)))
        (superOpMatrix (rightMulSuper ((s : ℂ) • Kᴴ))) := by
      have hL1 : superOpMatrix (leftMulSuper ((s : ℂ) • K)) = (s : ℂ) • superOpMatrix (leftMulSuper K) := by
        rw [← superOpMatrix_smul]; congr 1; ext X p q; simp [leftMulSuper]
      have hR1 : superOpMatrix (rightMulSuper ((s : ℂ) • Kᴴ)) = (s : ℂ) • superOpMatrix (rightMulSuper Kᴴ) := by
        rw [← superOpMatrix_smul]; congr 1; ext X p q; simp [rightMulSuper]
      rwa [hL1, hR1]
    rw [hSplitΨ, Matrix.exp_add_of_commute _ _ hComm',
      exp_superOpMatrix_leftMulSuper, exp_superOpMatrix_rightMulSuper, ← superOpMatrix_comp,
      superOpOfMatrix_superOpMatrix]
    have hEqConj : leftMulSuper (NormedSpace.exp ((s : ℂ) • K)) ∘ₗ
        rightMulSuper (NormedSpace.exp ((s : ℂ) • Kᴴ)) =
        conjMap (NormedSpace.exp ((s : ℂ) • K)) := by
      ext X p q
      simp only [LinearMap.comp_apply, leftMulSuper, rightMulSuper, conjMap,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hExpAdj : NormedSpace.exp ((s : ℂ) • Kᴴ) = (NormedSpace.exp ((s : ℂ) • K))ᴴ := by
        rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul]
        simp
      rw [hExpAdj, Matrix.mul_assoc]
    rw [hEqConj]
    exact IsCompletelyPositive.conjMap _
  -- Part 1: Complete positivity via Lie-Trotter telescoping + closedness of CP!
  have hCP : IsCompletelyPositive (gkslSemigroup H A t) := by
    have ht0 : 0 ≤ t.1 := t.2
    let MΦ := superOpMatrix Φ
    let MΨ := superOpMatrix Ψ
    have hML_eq : ML = MΦ + MΨ := by
      change superOpMatrix L = superOpMatrix Φ + superOpMatrix Ψ
      rw [hL_split, superOpMatrix_add]
    let B : ℕ → SuperOp dA dB := fun n =>
      NormedSpace.exp (((t.1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • MΨ) *
        (1 + ((t.1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • MΦ)
    have hB_CP : ∀ n : ℕ, IsCompletelyPositive (superOpOfMatrix (B n)) := by
      intro n
      rw [superOpOfMatrix_mul]
      refine (hExpΨ_CP (t.1 / ((n + 1 : ℕ) : ℝ))).comp ?_
      have h1 : superOpOfMatrix (1 + ((t.1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • MΦ) =
          LinearMap.id + ((t.1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • Φ := by
        apply superOpMatrix_injective
        rw [superOpMatrix_superOpOfMatrix, superOpMatrix_add, superOpMatrix_id, superOpMatrix_smul]
      rw [h1]
      exact IsCompletelyPositive.id.add
        (hΦ_CP.smul_real (div_nonneg ht0 (by positivity)))
    have hBpow_CP : ∀ (n k : ℕ), IsCompletelyPositive (superOpOfMatrix ((B n) ^ k)) := by
      intro n k
      induction k with
      | zero =>
        rw [pow_zero, superOpOfMatrix_one]
        exact IsCompletelyPositive.id
      | succ j ih =>
        rw [pow_succ, superOpOfMatrix_mul]
        exact ih.comp (hB_CP n)
    -- Show `Tendsto (fun n => (B n) ^ (n + 1)) atTop (𝓝 (exp (t • ML)))` via operator norm!
    have hTendsto : Filter.Tendsto (fun n : ℕ => (B n) ^ (n + 1)) Filter.atTop
        (𝓝 (NormedSpace.exp ((t.1 : ℂ) • ML))) := by
      refine tendsto_of_linfty_opNorm_sub_tendsto_zero ?_
      open scoped Matrix.Norms.Operator in
      -- Define uniform constant `R = ‖MΦ‖ + ‖MΨ‖ + 1`
      let R : ℝ := ‖MΦ‖ + ‖MΨ‖ + 1
      have hRpos : 0 < R := by dsimp [R]; positivity
      have hMΦ_le : ‖MΦ‖ ≤ R := by dsimp [R]; linarith [norm_nonneg MΨ]
      have hMΨ_le : ‖MΨ‖ ≤ R := by dsimp [R]; linarith [norm_nonneg MΦ]
      have hML_le : ‖ML‖ ≤ R := by
        rw [hML_eq]
        exact (norm_add_le MΦ MΨ).trans (by dsimp [R]; linarith)
      let C : ℝ := ((1 + t.1 * R) * R ^ 2 + 2 * R ^ 2) * Real.exp (t.1 * R)
      have hNormBound : ∀ n : ℕ,
          ‖(B n) ^ (n + 1) - NormedSpace.exp ((t.1 : ℂ) • ML)‖ ≤
            (t.1 ^ 2 * C * Real.exp (t.1 * R)) / ((n + 1 : ℕ) : ℝ) := by
        intro n
        let s : ℝ := t.1 / ((n + 1 : ℕ) : ℝ)
        have hs0 : 0 ≤ s := div_nonneg ht0 (by positivity)
        have hs_le : s ≤ t.1 := div_le_self ht0 (by exact_mod_cast Nat.succ_pos n)
        have hns : ((n + 1 : ℕ) : ℝ) * s = t.1 := by
          dsimp [s]; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
        let An : SuperOp dA dB := NormedSpace.exp ((s : ℂ) • ML)
        have hAn_pow : An ^ (n + 1) = NormedSpace.exp ((t.1 : ℂ) • ML) := by
          rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
          congr 2
          exact_mod_cast hns
        have hNorm1 : ‖(1 : SuperOp dA dB)‖ ≤ 1 := by
          by_cases hne : Nonempty (Bip dA dB × Bip dA dB)
          · have : Nonempty (Bip dA dB × Bip dA dB) := hne
            exact le_of_eq norm_one
          · rw [not_nonempty_iff] at hne
            have h0 : (1 : SuperOp dA dB) = 0 := Subsingleton.elim _ _
            rw [h0, norm_zero]; norm_num
        have hExpNorm : ∀ X : SuperOp dA dB, ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
          intro X
          rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
          have hSummR : Summable fun k : ℕ => ‖X‖ ^ k / (k.factorial : ℝ) :=
            Real.summable_pow_div_factorial ‖X‖
          have hTerm : ∀ k : ℕ, ‖((k.factorial : ℂ)⁻¹) • X ^ k‖ ≤ ‖X‖ ^ k / (k.factorial : ℝ) := by
            intro k
            rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
            cases k with
            | zero => simpa using hNorm1
            | succ j => exact norm_pow_le' X (Nat.succ_pos j)
          calc ‖∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • X ^ k‖
              ≤ ∑' k : ℕ, ‖((k.factorial : ℂ)⁻¹) • X ^ k‖ :=
                norm_tsum_le_tsum_norm (hSummR.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm)
            _ ≤ ∑' k : ℕ, ‖X‖ ^ k / (k.factorial : ℝ) :=
                Summable.tsum_le_tsum hTerm
                  (hSummR.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm) hSummR
            _ = Real.exp ‖X‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        have hNormAn : ‖An‖ ≤ Real.exp (s * R) := by
          have h1 := hExpNorm ((s : ℂ) • ML)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0] at h1
          exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hML_le hs0))
        have hNormBn : ‖B n‖ ≤ Real.exp (s * R) := by
          have hE := hExpNorm ((s : ℂ) • MΨ)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0] at hE
          have h1p : ‖(1 : SuperOp dA dB) + (s : ℂ) • MΦ‖ ≤ Real.exp (s * ‖MΦ‖) := by
            calc ‖(1 : SuperOp dA dB) + (s : ℂ) • MΦ‖
                ≤ ‖(1 : SuperOp dA dB)‖ + ‖(s : ℂ) • MΦ‖ := norm_add_le _ _
              _ ≤ 1 + s * ‖MΦ‖ := by
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]; linarith
              _ ≤ Real.exp (s * ‖MΦ‖) := by linarith [Real.add_one_le_exp (s * ‖MΦ‖)]
          calc ‖B n‖ ≤ ‖NormedSpace.exp ((s : ℂ) • MΨ)‖ * ‖(1 : SuperOp dA dB) + (s : ℂ) • MΦ‖ :=
                norm_mul_le _ _
            _ ≤ Real.exp (s * ‖MΨ‖) * Real.exp (s * ‖MΦ‖) :=
                mul_le_mul hE h1p (norm_nonneg _) (Real.exp_nonneg _)
            _ = Real.exp (s * (‖MΨ‖ + ‖MΦ‖)) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (s * R) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp [R]; linarith) hs0)
        -- Step difference `‖B n - An‖ ≤ s^2 * C`!
        have hStepDiff : ‖B n - An‖ ≤ s ^ 2 * C := by
          let EΨ := NormedSpace.exp ((s : ℂ) • MΨ) - (1 + (s : ℂ) • MΨ)
          let EL := An - (1 + (s : ℂ) • ML)
          have hAlg : B n - An =
              EΨ * (1 + (s : ℂ) • MΦ) + ((s : ℂ) ^ 2) • (MΨ * MΦ) - EL := by
            dsimp only [B, EΨ, EL, An, s]
            simp only [hML_eq, smul_add, sub_mul, add_mul, mul_add, one_mul, mul_one,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
            abel
          have hEΨ : ‖EΨ‖ ≤ (s * R) ^ 2 * Real.exp (t.1 * R) := by
            have h1 := norm_exp_sub_one_sub_le ((s : ℂ) • MΨ)
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0] at h1
            have h2 : (s * ‖MΨ‖) ^ 2 ≤ (s * R) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hs0 (norm_nonneg _))
                (mul_le_mul_of_nonneg_left hMΨ_le hs0) 2
            have h3 : Real.exp (s * ‖MΨ‖) ≤ Real.exp (t.1 * R) :=
              Real.exp_le_exp.mpr (calc s * ‖MΨ‖ ≤ s * R := mul_le_mul_of_nonneg_left hMΨ_le hs0
                _ ≤ t.1 * R := mul_le_mul_of_nonneg_right hs_le (le_of_lt hRpos))
            exact h1.trans (mul_le_mul h2 h3 (Real.exp_nonneg _) (sq_nonneg _))
          have hEL : ‖EL‖ ≤ (s * R) ^ 2 * Real.exp (t.1 * R) := by
            have h1 := norm_exp_sub_one_sub_le ((s : ℂ) • ML)
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0] at h1
            have h2 : (s * ‖ML‖) ^ 2 ≤ (s * R) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hs0 (norm_nonneg _))
                (mul_le_mul_of_nonneg_left hML_le hs0) 2
            have h3 : Real.exp (s * ‖ML‖) ≤ Real.exp (t.1 * R) :=
              Real.exp_le_exp.mpr (calc s * ‖ML‖ ≤ s * R := mul_le_mul_of_nonneg_left hML_le hs0
                _ ≤ t.1 * R := mul_le_mul_of_nonneg_right hs_le (le_of_lt hRpos))
            exact h1.trans (mul_le_mul h2 h3 (Real.exp_nonneg _) (sq_nonneg _))
          have h1MΦ : ‖(1 : SuperOp dA dB) + (s : ℂ) • MΦ‖ ≤ 1 + t.1 * R := by
            calc ‖(1 : SuperOp dA dB) + (s : ℂ) • MΦ‖
                ≤ ‖(1 : SuperOp dA dB)‖ + ‖(s : ℂ) • MΦ‖ := norm_add_le _ _
              _ ≤ 1 + s * ‖MΦ‖ := by
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]; linarith
              _ ≤ 1 + t.1 * R := by
                  have := mul_le_mul hs_le hMΦ_le (norm_nonneg _) ht0; linarith
          have hCross : ‖((s : ℂ) ^ 2) • (MΨ * MΦ)‖ ≤ s ^ 2 * R ^ 2 := by
            rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0]
            have hm : ‖MΨ * MΦ‖ ≤ R ^ 2 :=
              (norm_mul_le MΨ MΦ).trans (by rw [sq]; exact mul_le_mul hMΨ_le hMΦ_le (norm_nonneg _) (le_of_lt hRpos))
            exact mul_le_mul_of_nonneg_left hm (sq_nonneg s)
          have hOneLeExp : 1 ≤ Real.exp (t.1 * R) :=
            Real.one_le_exp (mul_nonneg ht0 (le_of_lt hRpos))
          have hCrossExp : ‖((s : ℂ) ^ 2) • (MΨ * MΦ)‖ ≤ s ^ 2 * R ^ 2 * Real.exp (t.1 * R) := by
            calc ‖((s : ℂ) ^ 2) • (MΨ * MΦ)‖ ≤ s ^ 2 * R ^ 2 := hCross
              _ = s ^ 2 * R ^ 2 * 1 := (mul_one _).symm
              _ ≤ s ^ 2 * R ^ 2 * Real.exp (t.1 * R) :=
                mul_le_mul_of_nonneg_left hOneLeExp (mul_nonneg (sq_nonneg s) (sq_nonneg R))
          have hProd1 : ‖EΨ * (1 + (s : ℂ) • MΦ)‖ ≤
              (s * R) ^ 2 * Real.exp (t.1 * R) * (1 + t.1 * R) :=
            (norm_mul_le _ _).trans (mul_le_mul hEΨ h1MΦ (norm_nonneg _)
              (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))
          have hTri : ‖B n - An‖ ≤
              ‖EΨ * (1 + (s : ℂ) • MΦ)‖ + ‖((s : ℂ) ^ 2) • (MΨ * MΦ)‖ + ‖EL‖ := by
            rw [hAlg]
            linarith [norm_sub_le (EΨ * (1 + (s : ℂ) • MΦ) + ((s : ℂ) ^ 2) • (MΨ * MΦ)) EL,
              norm_add_le (EΨ * (1 + (s : ℂ) • MΦ)) (((s : ℂ) ^ 2) • (MΨ * MΦ))]
          have hSum : (s * R) ^ 2 * Real.exp (t.1 * R) * (1 + t.1 * R) +
              s ^ 2 * R ^ 2 * Real.exp (t.1 * R) + (s * R) ^ 2 * Real.exp (t.1 * R) = s ^ 2 * C := by
            dsimp only [C]; ring
          linarith
        rw [← hAn_pow, pow_sub_pow_telescope (B n) An (n + 1)]
        calc ‖∑ k ∈ Finset.range (n + 1), (B n) ^ k * (B n - An) * An ^ (n + 1 - 1 - k)‖
            ≤ ∑ k ∈ Finset.range (n + 1), ‖(B n) ^ k * (B n - An) * An ^ (n + 1 - 1 - k)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range (n + 1), Real.exp (t.1 * R) * (s ^ 2 * C) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hPowB : ‖(B n) ^ k‖ ≤ Real.exp ((k : ℝ) * (s * R)) := by
                cases k with
                | zero => simp [hNorm1]
                | succ j =>
                  calc ‖(B n) ^ (j + 1)‖ ≤ ‖B n‖ ^ (j + 1) := norm_pow_le' _ (Nat.succ_pos j)
                    _ ≤ (Real.exp (s * R)) ^ (j + 1) := pow_le_pow_left₀ (norm_nonneg _) hNormBn _
                    _ = Real.exp (((j + 1 : ℕ) : ℝ) * (s * R)) := (Real.exp_natCast_mul _ _).symm
              have hPowA : ‖An ^ (n - k)‖ ≤ Real.exp (((n - k : ℕ) : ℝ) * (s * R)) := by
                cases hnk : n - k with
                | zero => simp [hNorm1]
                | succ j =>
                  calc ‖An ^ (j + 1)‖ ≤ ‖An‖ ^ (j + 1) := norm_pow_le' _ (Nat.succ_pos j)
                    _ ≤ (Real.exp (s * R)) ^ (j + 1) := pow_le_pow_left₀ (norm_nonneg _) hNormAn _
                    _ = Real.exp (((j + 1 : ℕ) : ℝ) * (s * R)) := (Real.exp_natCast_mul _ _).symm
              have hSumExp : ((k : ℝ) + ((n - k : ℕ) : ℝ)) * (s * R) ≤ t.1 * R := by
                have hAdd : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
                  exact_mod_cast Nat.add_sub_of_le hkn
                rw [hAdd]
                have hle : (n : ℝ) * s ≤ t.1 := by
                  rw [← hns]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hs0
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right hle (le_of_lt hRpos)
              have hProdExp : Real.exp ((k : ℝ) * (s * R)) * Real.exp (((n - k : ℕ) : ℝ) * (s * R)) ≤
                  Real.exp (t.1 * R) := by
                rw [← Real.exp_add, ← add_mul]
                exact Real.exp_le_exp.mpr hSumExp
              calc ‖(B n) ^ k * (B n - An) * An ^ (n + 1 - 1 - k)‖
                  ≤ ‖(B n) ^ k‖ * ‖B n - An‖ * ‖An ^ (n - k)‖ := by
                    simpa [Nat.add_sub_cancel] using
                      (norm_mul_le ((B n) ^ k * (B n - An)) (An ^ (n - k))).trans
                        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
                _ ≤ Real.exp ((k : ℝ) * (s * R)) * (s ^ 2 * C) *
                    Real.exp (((n - k : ℕ) : ℝ) * (s * R)) := by
                    have h1 := mul_le_mul hPowB hStepDiff (norm_nonneg _) (Real.exp_nonneg _)
                    exact mul_le_mul h1 hPowA (norm_nonneg _)
                      (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (by dsimp [C]; positivity)))
                _ = (Real.exp ((k : ℝ) * (s * R)) * Real.exp (((n - k : ℕ) : ℝ) * (s * R))) * (s ^ 2 * C) := by
                    ring
                _ ≤ Real.exp (t.1 * R) * (s ^ 2 * C) :=
                    mul_le_mul_of_nonneg_right hProdExp (mul_nonneg (sq_nonneg _) (by dsimp [C]; positivity))
          _ = ((n + 1 : ℕ) : ℝ) * (Real.exp (t.1 * R) * (s ^ 2 * C)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = (t.1 ^ 2 * C * Real.exp (t.1 * R)) / ((n + 1 : ℕ) : ℝ) := by
              dsimp only [s]
              have hnpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
              field_simp [hnpos]
      have hLim : Filter.Tendsto
          (fun n : ℕ => (t.1 ^ 2 * C * Real.exp (t.1 * R)) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := t.1 ^ 2 * C * Real.exp (t.1 * R))).div_atTop
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      exact squeeze_zero (fun _ => norm_nonneg _) hNormBound hLim
    exact (isCompletelyPositive_isClosed dA dB).mem_of_tendsto hTendsto
      (Filter.Eventually.of_forall fun n => hBpow_CP n (n + 1))
  -- Part 2: Trace preservation via power series and `trace (L X) = 0`!
  have hTP : IsTracePreserving (gkslSemigroup H A t) := by
    intro X
    change (superOpOfMatrix (NormedSpace.exp ((t.1 : ℂ) • ML)) X).trace = X.trace
    have hPowTr : ∀ k : ℕ, (superOpOfMatrix (ML ^ (k + 1)) X).trace = 0 := by
      intro k
      rw [pow_succ', superOpOfMatrix_mul, LinearMap.comp_apply, superOpOfMatrix_superOpMatrix]
      exact gkslGenerator_trace H A _
    have hSumm : Summable fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((t.1 : ℂ) • ML) ^ k :=
      matrix_expSeries_summable ((t.1 : ℂ) • ML)
    let τ : SuperOp dA dB →ₗ[ℂ] ℂ :=
      { toFun := fun M => (superOpOfMatrix M X).trace
        map_add' := fun M N => by
          have h1 : superOpOfMatrix (M + N) X = superOpOfMatrix M X + superOpOfMatrix N X := by
            ext p q; simp [superOpOfMatrix, add_mul, Finset.sum_add_distrib]
          rw [h1, Matrix.trace_add]
        map_smul' := fun c M => by
          have h1 : superOpOfMatrix (c • M) X = c • superOpOfMatrix M X := by
            ext p q; simp [superOpOfMatrix, Finset.mul_sum, mul_assoc]
          rw [RingHom.id_apply, h1, Matrix.trace_smul, smul_eq_mul] }
    have hτCont : Continuous τ := by
      have hTr : Continuous fun Y : Op dA dB => Y.trace :=
        continuous_finsetSum _ fun p _ => (continuous_apply p).comp (continuous_apply p)
      exact hTr.comp (continuous_superOpOfMatrix_apply X)
    change τ (NormedSpace.exp ((t.1 : ℂ) • ML)) = X.trace
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    have hMap := ContinuousLinearMap.map_tsum ⟨τ, hτCont⟩ hSumm
    change τ (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • ((t.1 : ℂ) • ML) ^ k) =
      ∑' k : ℕ, τ (((k.factorial : ℂ)⁻¹) • ((t.1 : ℂ) • ML) ^ k) at hMap
    rw [hMap]
    rw [tsum_eq_single 0]
    · simp [τ, superOpOfMatrix_one]
    · intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ j =>
        simp only [τ, LinearMap.coe_mk, AddHom.coe_mk, smul_pow, smul_smul]
        have h1 : superOpOfMatrix ((((j + 1).factorial : ℂ)⁻¹ * (t.1 : ℂ) ^ (j + 1)) • ML ^ (j + 1)) X =
            (((j + 1).factorial : ℂ)⁻¹ * (t.1 : ℂ) ^ (j + 1)) • superOpOfMatrix (ML ^ (j + 1)) X := by
          ext p q; simp [superOpOfMatrix, Finset.mul_sum, mul_assoc]
        rw [h1, Matrix.trace_smul, hPowTr j, smul_zero]
  exact ⟨hCP, hTP⟩

/-- Center of the matrix algebra `Matrix ι ι ℂ` consists of scalar multiples of `1`. -/
private lemma matrix_eq_smul_one_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℂ} (hComm : ∀ X : Matrix ι ι ℂ, A * X = X * A) :
    ∃ c : ℂ, A = c • (1 : Matrix ι ι ℂ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨A i₀ i₀, ?_⟩
  ext p q
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    have h := congrFun (congrFun (hComm (Matrix.single p i₀ 1)) p) i₀
    simp only [Matrix.mul_apply, Matrix.single_apply] at h
    rw [Finset.sum_eq_single p] at h
    · rw [Finset.sum_eq_single i₀] at h
      · simpa using h
      · intro r _ hr; simp [hr.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro r _ hr; simp [hr.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · have h := congrFun (congrFun (hComm (Matrix.single q q 1)) p) q
    simp only [Matrix.mul_apply, Matrix.single_apply] at h
    rw [Finset.sum_eq_single q] at h
    · have hR : ∑ x : ι, (if q = p ∧ q = x then (1 : ℂ) else 0) * A x q = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Ne.symm hpq]
      rw [hR] at h
      simpa [hpq] using h
    · intro r _ hr; simp [hr.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **Corollary 4 (Time-homogeneous GKSL characterization):**
For finite bipartite dimensions `dA, dB ≥ 2`, Hermitian `H : Op dA dB`, and jump
operators `A : Fin m → Op dA dB`, the GKSL semigroup `gkslSemigroup H A` exhibits no
finite-time disentanglement if and only if every jump operator `A α` is a scalar multiple
of the identity and `H = matKron HA 1 + matKron 1 HB` for Hermitian `HA, HB`. -/
theorem corollary_4_gksl_characterization {dA dB m : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {H : Op dA dB} (hH : H.IsHermitian) (A : Fin m → Op dA dB) :
    NoFiniteTimeDisentanglement (gkslSemigroup H A) ↔
      (∀ α : Fin m, ∃ c : ℂ, A α = c • (1 : Op dA dB)) ∧
      (∃ (HA : Matrix (Fin dA) (Fin dA) ℂ) (HB : Matrix (Fin dB) (Fin dB) ℂ),
        HA.IsHermitian ∧ HB.IsHermitian ∧ H = matKron HA 1 + matKron 1 HB) := by
  have hCont := gkslSemigroup_continuous H A
  have hCPTP := gkslSemigroup_isCPTP hH A
  have hZero := gkslSemigroup_zero H A
  rw [theorem_1_no_ftd_iff_local_unitary hA hB (gkslSemigroup H A) hCont hCPTP hZero]
  constructor
  · -- Necessity: `∀ t ≥ 0, IsLocalUnitaryChannel (gkslSemigroup H A t)`
    intro hLoc
    let L := gkslGenerator H A
    -- Right-hand derivative at `0`: `(t : ℂ)⁻¹ • (Λ t X - X) → L X` as `t → 0⁺`
    have hDeriv : ∀ X : Op dA dB,
        Filter.Tendsto
          (fun t : ℝ => ((t : ℂ)⁻¹) • (superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) X - X))
          (𝓝[>] (0 : ℝ)) (𝓝 (L X)) := by
      intro X
      have h1 := tendsto_matrix_exp_deriv_zero (superOpMatrix L)
      have h2 := ((continuous_superOpOfMatrix_apply X).continuousAt.tendsto).comp h1
      rw [superOpOfMatrix_superOpMatrix] at h2
      refine h2.congr fun t => ?_
      dsimp only [Function.comp_apply]
      ext p q
      have hIdX : X p q = ∑ r : Bip dA dB × Bip dA dB, (1 : SuperOp dA dB) (p, q) r * X r.1 r.2 := by
        have h := congrFun (congrFun (congrFun (congrArg DFunLike.coe (superOpOfMatrix_one (dA := dA) (dB := dB))) X) p) q
        exact h.symm
      change ∑ r : Bip dA dB × Bip dA dB,
          (((t : ℂ)⁻¹) * (NormedSpace.exp ((t : ℂ) • superOpMatrix L) (p, q) r - (1 : SuperOp dA dB) (p, q) r)) * X r.1 r.2 =
        ((t : ℂ)⁻¹) * ((∑ r : Bip dA dB × Bip dA dB, NormedSpace.exp ((t : ℂ) • superOpMatrix L) (p, q) r * X r.1 r.2) - X p q)
      rw [hIdX, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    -- Step 1: `L 1 = 0` (from unitality `Λ t 1 = 1` for all `t ≥ 0`)
    have hL1 : L 1 = 0 := by
      have hZero_fn : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ((t : ℂ)⁻¹) • (superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) 1 - 1) = 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rcases hLoc ⟨t, le_of_lt ht⟩ with ⟨UA, UB, hEq⟩
        have hΛ1 : superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) 1 = 1 := by
          have hApp := congrFun (congrArg DFunLike.coe hEq) (1 : Op dA dB)
          change superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) 1 =
            unitaryConj ⟨matKron UA.1 UB.1, matKron_mem_unitary UA UB⟩ 1 at hApp
          rw [hApp]
          change matKron UA.1 UB.1 * 1 * (matKron UA.1 UB.1)ᴴ = 1
          rw [Matrix.mul_one]
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (matKron_mem_unitary UA UB)
        rw [hΛ1, sub_self, smul_zero]
      exact tendsto_nhds_unique (hDeriv 1) (tendsto_const_nhds.congr' (hZero_fn.mono fun _ h => h.symm))
    have hSumAA : ∑ α : Fin m, A α * (A α)ᴴ = ∑ α : Fin m, (A α)ᴴ * A α := by
      have h1 : L 1 = ∑ α : Fin m, (A α * (A α)ᴴ - (A α)ᴴ * A α) := by
        simp only [L, gkslGenerator, Nat.cast_ofNat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one,
          Matrix.one_mul, sub_self, smul_zero, zero_add]
        refine Finset.sum_congr rfl fun α _ => ?_
        ext p q
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring
      rw [h1, Finset.sum_sub_distrib] at hL1
      exact sub_eq_zero.mp hL1
    -- Step 2: For every Hermitian `X`, `trace(X * L X) = 0`, forcing `[A α, X] = 0`!
    have hTrXLX : ∀ X : Op dA dB, X.IsHermitian → (X * L X).trace = 0 := by
      intro X _
      have hTrCont : Continuous fun Y : Op dA dB => Y.trace :=
        continuous_finsetSum _ fun p _ => (continuous_apply p).comp (continuous_apply p)
      have hLimX : Filter.Tendsto
          (fun t : ℝ => superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) X)
          (𝓝[>] (0 : ℝ)) (𝓝 X) := by
        have hC : Filter.Tendsto
            (fun t : ℝ => superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) X)
            (𝓝[>] (0 : ℝ))
            (𝓝 (superOpOfMatrix (NormedSpace.exp (((0 : ℝ) : ℂ) • superOpMatrix L)) X)) :=
          (((continuous_superOpOfMatrix_apply X).comp
            (continuous_matrix_exp_real (superOpMatrix L))).continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa [NormedSpace.exp_zero, superOpOfMatrix_one] using hC
      have hLimProd : Filter.Tendsto
          (fun t : ℝ =>
            ((superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) X + X) *
              (((t : ℂ)⁻¹) • (superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) X - X))).trace)
          (𝓝[>] (0 : ℝ)) (𝓝 (((X + X) * L X).trace)) :=
        (hTrCont.continuousAt.tendsto).comp ((hLimX.add tendsto_const_nhds).mul (hDeriv X))
      have hZero_fn : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ((superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) X + X) *
            (((t : ℂ)⁻¹) • (superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) X - X))).trace = 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rcases hLoc ⟨t, le_of_lt ht⟩ with ⟨UA, UB, hEq⟩
        let Y := superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) X
        have hYsq : (Y * Y).trace = (X * X).trace := by
          have hApp := congrFun (congrArg DFunLike.coe hEq) X
          change Y = matKron UA.1 UB.1 * X * (matKron UA.1 UB.1)ᴴ at hApp
          have hUU : (matKron UA.1 UB.1)ᴴ * matKron UA.1 UB.1 = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff'.mp (matKron_mem_unitary UA UB)
          rw [hApp]
          have hStep : matKron UA.1 UB.1 * X * (matKron UA.1 UB.1)ᴴ *
              (matKron UA.1 UB.1 * X * (matKron UA.1 UB.1)ᴴ) =
              matKron UA.1 UB.1 * (X * X) * (matKron UA.1 UB.1)ᴴ := by
            calc matKron UA.1 UB.1 * X * (matKron UA.1 UB.1)ᴴ *
                  (matKron UA.1 UB.1 * X * (matKron UA.1 UB.1)ᴴ)
                = matKron UA.1 UB.1 * X * ((matKron UA.1 UB.1)ᴴ * matKron UA.1 UB.1) * X *
                  (matKron UA.1 UB.1)ᴴ := by simp only [Matrix.mul_assoc]
              _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [hStep, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
        change ((Y + X) * (((t : ℂ)⁻¹) • (Y - X))).trace = 0
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.mul_sub,
          Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_mul_comm X Y, hYsq]
        ring
      have h2Tr : ((X + X) * L X).trace = 0 :=
        tendsto_nhds_unique hLimProd (tendsto_const_nhds.congr' (hZero_fn.mono fun _ h => h.symm))
      rw [Matrix.add_mul, Matrix.trace_add] at h2Tr
      linear_combination h2Tr / 2
    have hCommHerm : ∀ (α : Fin m) (X : Op dA dB), X.IsHermitian → A α * X = X * A α := by
      intro α X hX
      have hFrobSum :
          ∑ β : Fin m, (((A β * X - X * A β)ᴴ * (A β * X - X * A β)).trace).re = 0 := by
        have hC : ∑ β : Fin m, ((A β * X - X * A β)ᴴ * (A β * X - X * A β)).trace =
            (-2 : ℂ) * (X * L X).trace := by
          have hTerm : ∀ β : Fin m,
              ((A β * X - X * A β)ᴴ * (A β * X - X * A β)).trace =
              ((A β)ᴴ * A β * (X * X)).trace + (A β * (A β)ᴴ * (X * X)).trace -
                2 * (X * A β * X * (A β)ᴴ).trace := by
            intro β
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              hX.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
              Matrix.trace_sub, Matrix.trace_sub]
            have h1 : (X * (A β)ᴴ * (A β * X)).trace = ((A β)ᴴ * A β * (X * X)).trace :=
              calc (X * (A β)ᴴ * (A β * X)).trace
                  = (X * ((A β)ᴴ * A β * X)).trace := by simp only [Matrix.mul_assoc]
                _ = ((A β)ᴴ * A β * X * X).trace := Matrix.trace_mul_comm _ _
                _ = ((A β)ᴴ * A β * (X * X)).trace := by simp only [Matrix.mul_assoc]
            have h2 : ((A β)ᴴ * X * (X * A β)).trace = (A β * (A β)ᴴ * (X * X)).trace :=
              calc ((A β)ᴴ * X * (X * A β)).trace
                  = (A β * ((A β)ᴴ * X) * X).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
                _ = (A β * (A β)ᴴ * (X * X)).trace := by simp only [Matrix.mul_assoc]
            have h3 : (X * (A β)ᴴ * (X * A β)).trace = (X * A β * X * (A β)ᴴ).trace :=
              calc (X * (A β)ᴴ * (X * A β)).trace
                  = ((X * A β) * (X * (A β)ᴴ)).trace := Matrix.trace_mul_comm _ _
                _ = (X * A β * X * (A β)ᴴ).trace := by simp only [Matrix.mul_assoc]
            have h4 : ((A β)ᴴ * X * (A β * X)).trace = (X * A β * X * (A β)ᴴ).trace :=
              calc ((A β)ᴴ * X * (A β * X)).trace
                  = ((A β)ᴴ * (X * A β * X)).trace := by simp only [Matrix.mul_assoc]
                _ = (X * A β * X * (A β)ᴴ).trace := Matrix.trace_mul_comm _ _
            rw [h1, h2, h3, h4]; ring
          simp_rw [hTerm]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hS1 : ∑ β : Fin m, (A β * (A β)ᴴ * (X * X)).trace =
              ∑ β : Fin m, ((A β)ᴴ * A β * (X * X)).trace := by
            rw [← Matrix.trace_sum, ← Finset.sum_mul, hSumAA, Finset.sum_mul, Matrix.trace_sum]
          rw [hS1]
          -- Expand `(-2) * (X * L X).trace`
          have hXL : (X * L X).trace =
              ∑ β : Fin m, ((X * A β * X * (A β)ᴴ).trace - ((A β)ᴴ * A β * (X * X)).trace) := by
            simp only [L, gkslGenerator, Nat.cast_ofNat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add,
              Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
              Matrix.trace_sub, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
            have hH0 : (X * (H * X)).trace - (X * (X * H)).trace = 0 := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm X, Matrix.mul_assoc, sub_self]
            rw [hH0, mul_zero, zero_add]
            refine Finset.sum_congr rfl fun β _ => ?_
            have hA1 : (X * ((A β)ᴴ * A β * X)).trace = ((A β)ᴴ * A β * (X * X)).trace := by
              rw [Matrix.trace_mul_comm X, Matrix.mul_assoc]
            have hA2 : (X * (X * ((A β)ᴴ * A β))).trace = ((A β)ᴴ * A β * (X * X)).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
            have hA3 : (X * (A β * X * (A β)ᴴ)).trace = (X * A β * X * (A β)ᴴ).trace := by
              simp only [Matrix.mul_assoc]
            rw [hA1, hA2, hA3]; ring
          rw [hXL, Finset.sum_sub_distrib]
          ring
        rw [← Complex.re_sum, hC, hTrXLX X hX, mul_zero, Complex.zero_re]
      have hFrobTerm : ∀ β : Fin m,
          (((A β * X - X * A β)ᴴ * (A β * X - X * A β)).trace).re =
          ∑ p : Bip dA dB, ∑ q : Bip dA dB, ‖(A β * X - X * A β) p q‖ ^ 2 := by
        intro β
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hTermNN : ∀ β : Fin m,
          0 ≤ (((A β * X - X * A β)ᴴ * (A β * X - X * A β)).trace).re := fun β => by
        rw [hFrobTerm β]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hZero_α : ∑ p : Bip dA dB, ∑ q : Bip dA dB, ‖(A α * X - X * A α) p q‖ ^ 2 = 0 := by
        rw [← hFrobTerm α]
        exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun β _ => hTermNN β).mp
          hFrobSum α (Finset.mem_univ α)
      have hEntry0 : ∀ p q : Bip dA dB, (A α * X - X * A α) p q = 0 := by
        intro p q
        have hp := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hZero_α p (Finset.mem_univ p)
        have hq := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun _ _ =>
          sq_nonneg _).mp hp q (Finset.mem_univ q)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)
      exact sub_eq_zero.mp (Matrix.ext hEntry0)
    -- Every matrix decomposes as `H₁ + i H₂` with `H₁, H₂` Hermitian, so `A α` is central hence scalar!
    have hScalar : ∀ α : Fin m, ∃ c : ℂ, A α = c • (1 : Op dA dB) := by
      intro α
      have : Nonempty (Bip dA dB) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
      refine matrix_eq_smul_one_of_commute fun X => ?_
      let H₁ : Op dA dB := ((2 : ℂ)⁻¹) • (X + Xᴴ)
      let H₂ : Op dA dB := ((2 * Complex.I : ℂ)⁻¹) • (X - Xᴴ)
      have hH₁ : H₁.IsHermitian := by
        change H₁ᴴ = H₁
        simp only [H₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, star_inv₀, Complex.star_def, map_ofNat]
        rw [add_comm]
      have hH₂ : H₂.IsHermitian := by
        change H₂ᴴ = H₂
        simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, star_inv₀, star_mul', Complex.star_def,
          Complex.conj_I, map_ofNat]
        ext p q
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        have hmul : (2 * -Complex.I)⁻¹ = -((2 * Complex.I)⁻¹) := by rw [mul_neg, inv_neg]
        rw [hmul]; ring
      have hXeq : X = H₁ + Complex.I • H₂ := by
        ext p q
        simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring
      have hc1 := hCommHerm α H₁ hH₁
      have hc2 := hCommHerm α H₂ hH₂
      rw [hXeq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul (A α) Complex.I H₂,
        Matrix.smul_mul Complex.I H₂ (A α), hc1, hc2]
    refine ⟨hScalar, ?_⟩
    -- Step 3: Dissipator vanishes identically, so `L X = -i [H, X]`; extract local `HA, HB`!
    have hL_ham : ∀ X : Op dA dB, L X = (-Complex.I) • (H * X - X * H) := by
      intro X
      simp only [L, gkslGenerator, Nat.cast_ofNat, LinearMap.coe_mk, AddHom.coe_mk]
      have hD0 : ∑ α : Fin m,
          (A α * X * (A α)ᴴ - ((2 : ℂ)⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α))) = 0 := by
        refine Finset.sum_eq_zero fun α _ => ?_
        rcases hScalar α with ⟨c, hc⟩
        rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        ext p q
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_apply, smul_eq_mul]
        ring
      rw [hD0, add_zero]
    let HA : Matrix (Fin dA) (Fin dA) ℂ := (((dB : ℕ) : ℂ)⁻¹) • partialTraceB H
    let HB : Matrix (Fin dB) (Fin dB) ℂ := (((dA : ℕ) : ℂ)⁻¹) • partialTraceA H
    have hdA_ne : ((dA : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdB_ne : ((dB : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hHA_H : HA.IsHermitian := by
      change HAᴴ = HA
      dsimp only [HA]
      rw [Matrix.conjTranspose_smul, (partialTraceB_isHermitian hH).eq]
      simp
    have hHB_H : HB.IsHermitian := by
      change HBᴴ = HB
      dsimp only [HB]
      rw [Matrix.conjTranspose_smul, (partialTraceA_isHermitian hH).eq]
      simp
    -- Partial trace of `L(X ⊗ I/dB)` equals `-i [HA, X]`, and of `L(I/dA ⊗ Y)` equals `-i [HB, Y]`!
    have hTrB_L : ∀ X : Matrix (Fin dA) (Fin dA) ℂ,
        partialTraceB (L (matKron X ((((dB : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin dB) (Fin dB) ℂ)))) =
        (-Complex.I) • (HA * X - X * HA) := by
      intro X
      rw [hL_ham]
      ext i k
      simp only [partialTraceB, HA, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.mul_apply, matKron, Matrix.one_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib]
      have hL1 : ∑ j : Fin dB,
          (∑ x : Bip dA dB, H (i, j) x * (X x.1 k * (((dB : ℕ) : ℂ)⁻¹ * if x.2 = j then 1 else 0))) =
          ∑ r : Fin dA, (((dB : ℕ) : ℂ)⁻¹ * ∑ j : Fin dB, H (i, j) (r, j)) * X r k := by
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro s _ hs; simp [hs]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hL2 : ∑ j : Fin dB,
          (∑ x : Bip dA dB, (X i x.1 * (((dB : ℕ) : ℂ)⁻¹ * if j = x.2 then 1 else 0)) * H x (k, j)) =
          ∑ r : Fin dA, X i r * (((dB : ℕ) : ℂ)⁻¹ * ∑ j : Fin dB, H (r, j) (k, j)) := by
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro s _ hs; simp [hs.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hL1, hL2]
    have hTrA_L : ∀ Y : Matrix (Fin dB) (Fin dB) ℂ,
        partialTraceA (L (matKron ((((dA : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin dA) (Fin dA) ℂ)) Y)) =
        (-Complex.I) • (HB * Y - Y * HB) := by
      intro Y
      rw [hL_ham]
      ext j l
      simp only [partialTraceA, HB, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.mul_apply, matKron, Matrix.one_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib]
      have hL1 : ∑ i : Fin dA,
          (∑ x : Bip dA dB, H (i, j) x * ((((dA : ℕ) : ℂ)⁻¹ * if x.1 = i then 1 else 0) * Y x.2 l)) =
          ∑ s : Fin dB, (((dA : ℕ) : ℂ)⁻¹ * ∑ i : Fin dA, H (i, j) (i, s)) * Y s l := by
        simp_rw [Fintype.sum_prod_type]
        have hSwap : ∀ i : Fin dA,
            ∑ a : Fin dA, ∑ s : Fin dB,
              H (i, j) (a, s) * ((((dA : ℕ) : ℂ)⁻¹ * if a = i then 1 else 0) * Y s l) =
            ∑ s : Fin dB, H (i, j) (i, s) * (((dA : ℕ) : ℂ)⁻¹ * Y s l) := fun i => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro a _ ha; simp [ha]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        simp_rw [hSwap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hL2 : ∑ i : Fin dA,
          (∑ x : Bip dA dB, ((((dA : ℕ) : ℂ)⁻¹ * if i = x.1 then 1 else 0) * Y j x.2) * H x (i, l)) =
          ∑ s : Fin dB, Y j s * (((dA : ℕ) : ℂ)⁻¹ * ∑ i : Fin dA, H (i, s) (i, l)) := by
        simp_rw [Fintype.sum_prod_type]
        have hSwap : ∀ i : Fin dA,
            ∑ a : Fin dA, ∑ s : Fin dB,
              ((((dA : ℕ) : ℂ)⁻¹ * if i = a then 1 else 0) * Y j s) * H (a, s) (i, l) =
            ∑ s : Fin dB, (((dA : ℕ) : ℂ)⁻¹ * Y j s) * H (i, s) (i, l) := fun i => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro a _ ha; simp [ha.symm]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        simp_rw [hSwap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hL1, hL2]
    -- Differentiating `Λ t (X ⊗ Y) = Tr_B(Λ t (X ⊗ I/dB)) ⊗ Tr_A(Λ t (I/dA ⊗ Y))` at `t = 0⁺`!
    have hCommDiff : ∀ (X : Matrix (Fin dA) (Fin dA) ℂ) (Y : Matrix (Fin dB) (Fin dB) ℂ),
        L (matKron X Y) =
          matKron ((-Complex.I) • (HA * X - X * HA)) Y +
          matKron X ((-Complex.I) • (HB * Y - Y * HB)) := by
      intro X Y
      let ΛOp : ℝ → Op dA dB → Op dA dB := fun t Z =>
        superOpOfMatrix (NormedSpace.exp ((t : ℂ) • superOpMatrix L)) Z
      let fA : ℝ → Matrix (Fin dA) (Fin dA) ℂ := fun t =>
        partialTraceB (ΛOp t (matKron X ((((dB : ℕ) : ℂ)⁻¹) • 1)))
      let fB : ℝ → Matrix (Fin dB) (Fin dB) ℂ := fun t =>
        partialTraceA (ΛOp t (matKron ((((dA : ℕ) : ℂ)⁻¹) • 1) Y))
      have hContTrB : Continuous (partialTraceB (dA := dA) (dB := dB)) :=
        continuous_pi fun i => continuous_pi fun k => by
          change Continuous fun a : Op dA dB => ∑ j : Fin dB, a (i, j) (k, j)
          exact continuous_finsetSum _ fun j _ => (continuous_apply (k, j)).comp (continuous_apply (i, j))
      have hContTrA : Continuous (partialTraceA (dA := dA) (dB := dB)) :=
        continuous_pi fun j => continuous_pi fun l => by
          change Continuous fun a : Op dA dB => ∑ i : Fin dA, a (i, j) (i, l)
          exact continuous_finsetSum _ fun i _ => (continuous_apply (i, l)).comp (continuous_apply (i, j))
      have hContKron : Continuous fun p : Matrix (Fin dA) (Fin dA) ℂ × Matrix (Fin dB) (Fin dB) ℂ =>
          matKron p.1 p.2 :=
        continuous_pi fun r => continuous_pi fun s =>
          ((continuous_apply s.1).comp ((continuous_apply r.1).comp continuous_fst)).mul
            ((continuous_apply s.2).comp ((continuous_apply r.2).comp continuous_snd))
      have hfA_d : Filter.Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (fA t - X))
          (𝓝[>] (0 : ℝ)) (𝓝 ((-Complex.I) • (HA * X - X * HA))) := by
        have h1 := (hContTrB.continuousAt.tendsto).comp
          (hDeriv (matKron X ((((dB : ℕ) : ℂ)⁻¹) • 1)))
        rw [hTrB_L X] at h1
        refine h1.congr fun t => ?_
        dsimp only [Function.comp_apply]
        have hTrX : partialTraceB (matKron X ((((dB : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin dB) (Fin dB) ℂ))) = X := by
          rw [partialTraceB_matKron, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
            smul_eq_mul, inv_mul_cancel₀ hdB_ne, one_smul]
        ext i k
        conv_rhs => rw [← hTrX]
        simp only [fA, ΛOp, partialTraceB, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have hfB_d : Filter.Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (fB t - Y))
          (𝓝[>] (0 : ℝ)) (𝓝 ((-Complex.I) • (HB * Y - Y * HB))) := by
        have h1 := (hContTrA.continuousAt.tendsto).comp
          (hDeriv (matKron ((((dA : ℕ) : ℂ)⁻¹) • 1) Y))
        rw [hTrA_L Y] at h1
        refine h1.congr fun t => ?_
        dsimp only [Function.comp_apply]
        have hTrY : partialTraceA (matKron ((((dA : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin dA) (Fin dA) ℂ)) Y) = Y := by
          rw [partialTraceA_matKron, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
            smul_eq_mul, inv_mul_cancel₀ hdA_ne, one_smul]
        ext j l
        conv_rhs => rw [← hTrY]
        simp only [fB, ΛOp, partialTraceA, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have hfB_lim : Filter.Tendsto fB (𝓝[>] (0 : ℝ)) (𝓝 Y) := by
        have hC : Filter.Tendsto fB (𝓝[>] (0 : ℝ)) (𝓝 (fB 0)) :=
          ((hContTrA.comp ((continuous_superOpOfMatrix_apply
            (matKron ((((dA : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin dA) (Fin dA) ℂ)) Y)).comp
            (continuous_matrix_exp_real (superOpMatrix L)))).continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have h0 : fB 0 = Y := by
          simp only [fB, ΛOp, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero,
            superOpOfMatrix_one, LinearMap.id_apply, partialTraceA_matKron, Matrix.trace_smul,
            Matrix.trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hdA_ne, one_smul]
        simpa [h0] using hC
      have hProdLim : Filter.Tendsto
          (fun t : ℝ => matKron (((t : ℂ)⁻¹) • (fA t - X)) (fB t) +
            matKron X (((t : ℂ)⁻¹) • (fB t - Y)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (matKron ((-Complex.I) • (HA * X - X * HA)) Y +
            matKron X ((-Complex.I) • (HB * Y - Y * HB)))) :=
        ((hContKron.continuousAt.tendsto).comp (hfA_d.prodMk_nhds hfB_lim)).add
          ((hContKron.continuousAt.tendsto).comp (tendsto_const_nhds.prodMk_nhds hfB_d))
      have hEvEq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ((t : ℂ)⁻¹) • (ΛOp t (matKron X Y) - matKron X Y) =
          matKron (((t : ℂ)⁻¹) • (fA t - X)) (fB t) + matKron X (((t : ℂ)⁻¹) • (fB t - Y)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rcases hLoc ⟨t, le_of_lt ht⟩ with ⟨UA, UB, hEq⟩
        have hUA : UA.1 * UA.1ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UA.2
        have hUB : UB.1 * UB.1ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UB.2
        have hΛ_apply : ∀ Z : Op dA dB, ΛOp t Z = matKron UA.1 UB.1 * Z * (matKron UA.1 UB.1)ᴴ := by
          intro Z
          exact congrFun (congrArg DFunLike.coe hEq) Z
        have hfA_eq : fA t = UA.1 * X * UA.1ᴴ := by
          dsimp only [fA]
          rw [hΛ_apply, matKron_conjTranspose, matKron_mul, matKron_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_one, hUB, partialTraceB_matKron, Matrix.trace_smul,
            Matrix.trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hdB_ne, one_smul]
        have hfB_eq : fB t = UB.1 * Y * UB.1ᴴ := by
          dsimp only [fB]
          rw [hΛ_apply, matKron_conjTranspose, matKron_mul, matKron_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_one, hUA, partialTraceA_matKron, Matrix.trace_smul,
            Matrix.trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hdA_ne, one_smul]
        have hΛXY : ΛOp t (matKron X Y) = matKron (fA t) (fB t) := by
          rw [hΛ_apply, matKron_conjTranspose, matKron_mul, matKron_mul, hfA_eq, hfB_eq]
        rw [hΛXY]
        ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, matKron, Matrix.of_apply,
          smul_eq_mul]
        ring
      exact tendsto_nhds_unique (hDeriv (matKron X Y)) (hProdLim.congr' (hEvEq.mono fun _ h => h.symm))
    -- Hence `Δ := H - (HA ⊗ 1 + 1 ⊗ HB)` commutes with every matrix, so `Δ = c • 1` (real `c`)!
    let Δ : Op dA dB := H - (matKron HA 1 + matKron 1 HB)
    have hΔ_H : Δ.IsHermitian := by
      change (H - (matKron HA 1 + matKron 1 HB))ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, matKron_conjTranspose,
        matKron_conjTranspose, hH.eq, hHA_H.eq, hHB_H.eq, Matrix.conjTranspose_one,
        Matrix.conjTranspose_one]
    have hΔ_comm_kron : ∀ (X : Matrix (Fin dA) (Fin dA) ℂ) (Y : Matrix (Fin dB) (Fin dB) ℂ),
        Δ * matKron X Y = matKron X Y * Δ := by
      intro X Y
      have h1 := hCommDiff X Y
      rw [hL_ham] at h1
      have hRHS :
          matKron ((-Complex.I) • (HA * X - X * HA)) Y + matKron X ((-Complex.I) • (HB * Y - Y * HB)) =
          (-Complex.I) • ((matKron HA 1 + matKron 1 HB) * matKron X Y -
            matKron X Y * (matKron HA 1 + matKron 1 HB)) := by
        rw [matKron_smul_left, matKron_smul_right, ← smul_add]
        congr 1
        rw [Matrix.add_mul, Matrix.mul_add, matKron_mul, matKron_mul, matKron_mul, matKron_mul,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
        ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
        simp only [Matrix.add_apply, Matrix.sub_apply, matKron, Matrix.of_apply]
        ring
      rw [hRHS] at h1
      have hCancel := congrArg (fun M : Op dA dB => Complex.I • M) h1
      simp only [smul_smul, Complex.I_mul_I, mul_neg, neg_neg, one_smul] at hCancel
      have hSub : Δ * matKron X Y - matKron X Y * Δ = 0 := by
        dsimp only [Δ]
        rw [Matrix.sub_mul, Matrix.mul_sub]
        have h2 : H * matKron X Y - matKron X Y * H -
            ((matKron HA 1 + matKron 1 HB) * matKron X Y -
              matKron X Y * (matKron HA 1 + matKron 1 HB)) = 0 := sub_eq_zero.mpr hCancel
        calc H * matKron X Y - (matKron HA 1 + matKron 1 HB) * matKron X Y -
              (matKron X Y * H - matKron X Y * (matKron HA 1 + matKron 1 HB))
            = (H * matKron X Y - matKron X Y * H) -
              ((matKron HA 1 + matKron 1 HB) * matKron X Y -
                matKron X Y * (matKron HA 1 + matKron 1 HB)) := by abel
          _ = 0 := h2
      exact sub_eq_zero.mp hSub
    have hΔ_comm : ∀ Z : Op dA dB, Δ * Z = Z * Δ := by
      intro Z
      rw [matrix_eq_sum_single Z, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun pq _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rcases pq with ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩
      have hS : Matrix.single (p₁, p₂) (q₁, q₂) (1 : ℂ) =
          matKron (Matrix.single p₁ q₁ (1 : ℂ)) (Matrix.single p₂ q₂ (1 : ℂ)) := by
        ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
        simp only [Matrix.single_apply, matKron, Matrix.of_apply, Prod.mk.injEq]
        by_cases h1 : p₁ = r₁ <;> by_cases h2 : p₂ = r₂ <;>
          by_cases h3 : q₁ = s₁ <;> by_cases h4 : q₂ = s₂ <;> simp [h1, h2, h3, h4]
      rw [hS]
      exact hΔ_comm_kron _ _
    have : Nonempty (Bip dA dB) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    obtain ⟨c, hc⟩ := matrix_eq_smul_one_of_commute hΔ_comm
    have hc_real : star c = c := by
      have h1 := congrFun (congrFun hΔ_H.eq (⟨0, by omega⟩, ⟨0, by omega⟩))
        (⟨0, by omega⟩, ⟨0, by omega⟩)
      simp only [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
      exact h1
    refine ⟨HA + c • (1 : Matrix (Fin dA) (Fin dA) ℂ), HB, ?_, hHB_H, ?_⟩
    · change (HA + c • 1)ᴴ = HA + c • 1
      rw [Matrix.conjTranspose_add, hHA_H.eq, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hc_real]
    · rw [matKron_add_left,
        matKron_smul_left c (1 : Matrix (Fin dA) (Fin dA) ℂ) (1 : Matrix (Fin dB) (Fin dB) ℂ),
        matKron_one]
      have hEq : H = Δ + (matKron HA 1 + matKron 1 HB) := (sub_add_cancel _ _).symm
      rw [hEq, hc]
      abel
  · -- Sufficiency: scalar jumps + local Hamiltonian yields local unitary semigroup!
    rintro ⟨hScalar, HA, HB, hHA_H, hHB_H, hH_eq⟩
    intro t
    -- Show `gkslGenerator H A = leftMulSuper (-i H) + rightMulSuper (i H)`
    have hGenEq : gkslGenerator H A =
        leftMulSuper ((-Complex.I) • H) + rightMulSuper (Complex.I • H) := by
      refine LinearMap.ext fun X => ?_
      simp only [gkslGenerator, Nat.cast_ofNat, leftMulSuper, rightMulSuper, LinearMap.add_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hD0 : ∑ α : Fin m,
          (A α * X * (A α)ᴴ - ((2 : ℂ)⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α))) = 0 := by
        refine Finset.sum_eq_zero fun α _ => ?_
        rcases hScalar α with ⟨c, hc⟩
        rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        ext r s
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_apply, smul_eq_mul]
        ring
      rw [hD0, add_zero]
      ext p q
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_mul,
        Matrix.mul_smul, smul_eq_mul]
      ring
    -- Define `UA := exp (-i t HA)` and `UB := exp (-i t HB)`, both unitary!
    let UA_mat : Matrix (Fin dA) (Fin dA) ℂ := NormedSpace.exp (((t.1 : ℂ) * (-Complex.I)) • HA)
    let UB_mat : Matrix (Fin dB) (Fin dB) ℂ := NormedSpace.exp (((t.1 : ℂ) * (-Complex.I)) • HB)
    have hUA_u : UA_mat ∈ Matrix.unitaryGroup (Fin dA) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      dsimp only [UA_mat]
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hHA_H.eq]
      have hNeg : star ((t.1 : ℂ) * -Complex.I) = -((t.1 : ℂ) * -Complex.I) := by
        simp [Complex.conj_I]
      have hCommNeg : Commute (-(((t.1 : ℂ) * -Complex.I) • HA)) (((t.1 : ℂ) * -Complex.I) • HA) := by
        change (-(((t.1 : ℂ) * -Complex.I) • HA)) * (((t.1 : ℂ) * -Complex.I) • HA) =
          (((t.1 : ℂ) * -Complex.I) • HA) * (-(((t.1 : ℂ) * -Complex.I) • HA))
        rw [Matrix.neg_mul, Matrix.mul_neg]
      rw [hNeg, neg_smul, ← Matrix.exp_add_of_commute _ _ hCommNeg, neg_add_cancel,
        NormedSpace.exp_zero]
    have hUB_u : UB_mat ∈ Matrix.unitaryGroup (Fin dB) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      dsimp only [UB_mat]
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hHB_H.eq]
      have hNeg : star ((t.1 : ℂ) * -Complex.I) = -((t.1 : ℂ) * -Complex.I) := by
        simp [Complex.conj_I]
      have hCommNeg : Commute (-(((t.1 : ℂ) * -Complex.I) • HB)) (((t.1 : ℂ) * -Complex.I) • HB) := by
        change (-(((t.1 : ℂ) * -Complex.I) • HB)) * (((t.1 : ℂ) * -Complex.I) • HB) =
          (((t.1 : ℂ) * -Complex.I) • HB) * (-(((t.1 : ℂ) * -Complex.I) • HB))
        rw [Matrix.neg_mul, Matrix.mul_neg]
      rw [hNeg, neg_smul, ← Matrix.exp_add_of_commute _ _ hCommNeg, neg_add_cancel,
        NormedSpace.exp_zero]
    -- Show `exp (-i t H) = matKron UA_mat UB_mat`!
    have hExpKron : NormedSpace.exp (((t.1 : ℂ) * (-Complex.I)) • H) = matKron UA_mat UB_mat := by
      have hExpA : NormedSpace.exp (matKron (((t.1 : ℂ) * (-Complex.I)) • HA) (1 : Matrix (Fin dB) (Fin dB) ℂ)) =
          matKron UA_mat 1 := by
        dsimp only [UA_mat]
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
        dsimp only
        have hPow : ∀ n : ℕ,
            (matKron (((t.1 : ℂ) * (-Complex.I)) • HA) (1 : Matrix (Fin dB) (Fin dB) ℂ)) ^ n =
            matKron ((((t.1 : ℂ) * (-Complex.I)) • HA) ^ n) 1 := by
          intro n
          induction n with
          | zero => simp [matKron_one]
          | succ k ih => rw [pow_succ, pow_succ, ih, matKron_mul, Matrix.mul_one]
        simp_rw [hPow, ← matKron_smul_left]
        let φ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Op dA dB :=
          { toFun := fun M => matKron M 1
            map_add' := fun M N => matKron_add_left M N 1
            map_smul' := fun c M => by rw [RingHom.id_apply, matKron_smul_left] }
        have hφCont : Continuous φ :=
          continuous_pi fun r => continuous_pi fun s =>
            ((continuous_apply s.1).comp (continuous_apply r.1)).mul continuous_const
        have hSumm : Summable fun n : ℕ =>
            ((n.factorial : ℂ)⁻¹) • (((t.1 : ℂ) * (-Complex.I)) • HA) ^ n :=
          matrix_expSeries_summable (((t.1 : ℂ) * (-Complex.I)) • HA)
        exact (ContinuousLinearMap.map_tsum ⟨φ, hφCont⟩ hSumm).symm
      have hExpB : NormedSpace.exp (matKron (1 : Matrix (Fin dA) (Fin dA) ℂ) (((t.1 : ℂ) * (-Complex.I)) • HB)) =
          matKron 1 UB_mat := by
        dsimp only [UB_mat]
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
        dsimp only
        have hPow : ∀ n : ℕ,
            (matKron (1 : Matrix (Fin dA) (Fin dA) ℂ) (((t.1 : ℂ) * (-Complex.I)) • HB)) ^ n =
            matKron 1 ((((t.1 : ℂ) * (-Complex.I)) • HB) ^ n) := by
          intro n
          induction n with
          | zero => simp [matKron_one]
          | succ k ih => rw [pow_succ, pow_succ, ih, matKron_mul, Matrix.mul_one]
        simp_rw [hPow, ← matKron_smul_right]
        let φ : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Op dA dB :=
          { toFun := fun M => matKron 1 M
            map_add' := fun M N => matKron_add_right 1 M N
            map_smul' := fun c M => by rw [RingHom.id_apply, matKron_smul_right] }
        have hφCont : Continuous φ :=
          continuous_pi fun r => continuous_pi fun s =>
            continuous_const.mul ((continuous_apply s.2).comp (continuous_apply r.2))
        have hSumm : Summable fun n : ℕ =>
            ((n.factorial : ℂ)⁻¹) • (((t.1 : ℂ) * (-Complex.I)) • HB) ^ n :=
          matrix_expSeries_summable (((t.1 : ℂ) * (-Complex.I)) • HB)
        exact (ContinuousLinearMap.map_tsum ⟨φ, hφCont⟩ hSumm).symm
      have hCommAB : Commute
          (matKron (((t.1 : ℂ) * (-Complex.I)) • HA) (1 : Matrix (Fin dB) (Fin dB) ℂ))
          (matKron (1 : Matrix (Fin dA) (Fin dA) ℂ) (((t.1 : ℂ) * (-Complex.I)) • HB)) := by
        change matKron _ _ * matKron _ _ = matKron _ _ * matKron _ _
        rw [matKron_mul, matKron_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hH_eq, smul_add, ← matKron_smul_left, ← matKron_smul_right,
        Matrix.exp_add_of_commute _ _ hCommAB, hExpA, hExpB, matKron_mul,
        Matrix.mul_one, Matrix.one_mul]
    -- Show `gkslSemigroup H A t = unitaryConj ⟨matKron UA_mat UB_mat, _⟩`!
    refine ⟨⟨UA_mat, hUA_u⟩, ⟨UB_mat, hUB_u⟩, ?_⟩
    apply superOpMatrix_injective
    dsimp only [gkslSemigroup]
    rw [superOpMatrix_superOpOfMatrix, hGenEq, superOpMatrix_add, smul_add]
    have hL1 : (t.1 : ℂ) • superOpMatrix (leftMulSuper ((-Complex.I) • H)) =
        superOpMatrix (leftMulSuper (((t.1 : ℂ) * (-Complex.I)) • H)) := by
      rw [← superOpMatrix_smul]; congr 1; ext X p q; simp [leftMulSuper]; ring
    have hR1 : (t.1 : ℂ) • superOpMatrix (rightMulSuper (Complex.I • H)) =
        superOpMatrix (rightMulSuper (((t.1 : ℂ) * Complex.I) • H)) := by
      rw [← superOpMatrix_smul]; congr 1; ext X p q; simp [rightMulSuper]; ring
    have hCommLR : Commute
        (superOpMatrix (leftMulSuper (((t.1 : ℂ) * (-Complex.I)) • H)))
        (superOpMatrix (rightMulSuper (((t.1 : ℂ) * Complex.I) • H))) := by
      change _ * _ = _ * _
      rw [← superOpMatrix_comp, ← superOpMatrix_comp]
      congr 1; ext X p q; simp [leftMulSuper, rightMulSuper, Matrix.mul_assoc]
    rw [hL1, hR1, Matrix.exp_add_of_commute _ _ hCommLR,
      exp_superOpMatrix_leftMulSuper, exp_superOpMatrix_rightMulSuper, ← superOpMatrix_comp]
    congr 1
    ext X p q
    simp only [LinearMap.comp_apply, leftMulSuper, rightMulSuper, unitaryConj,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hExpAdj : NormedSpace.exp (((t.1 : ℂ) * Complex.I) • H) =
        (NormedSpace.exp (((t.1 : ℂ) * (-Complex.I)) • H))ᴴ := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
      congr 1; simp [Complex.conj_I]
    rw [hExpAdj, hExpKron, Matrix.mul_assoc]

/-! ### 4. Proposition 5: Maximally Entangled Witness-State GKSL Identity -/

/-- Maximally entangled unit vector `ψ₀ = (1 / √d) ∑_j |j, j⟩` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def maxEntVec (d : ℕ) : Bip d d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0

/-- Rank-one projector `P_k` of the `k`-th Weyl-translated maximally entangled state. -/
noncomputable def weylBellProj {d : ℕ} (hd : 2 ≤ d) (k : Fin d × Fin d) : Op d d :=
  have : NeZero d := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  projVec (matKron (weylMat d k.1 k.2) 1 *ᵥ maxEntVec d)

/-- Proposition 5 block-positive witness `W_k = ((d - 1) / d) (1 - d P_k)`. -/
noncomputable def prop5Witness {d : ℕ} (hd : 2 ≤ d) (k : Fin d × Fin d) : Op d d :=
  ((((d : ℂ) - 1) / (d : ℂ))) • ((1 : Op d d) - (d : ℂ) • weylBellProj hd k)

/-- Proposition 5 boundary separable state `ρ_k = (1 + d P_k) / (d (d + 1))`. -/
noncomputable def prop5State {d : ℕ} (hd : 2 ≤ d) (k : Fin d × Fin d) : Op d d :=
  (((d * (d + 1) : ℕ) : ℂ)⁻¹) • ((1 : Op d d) + (d : ℂ) • weylBellProj hd k)

/-- **Proposition 5 (Maximally entangled witness-state GKSL identity):**
For `d ≥ 2`:
1. Every `W_k` is block-positive (`IsBlockPositive (prop5Witness hd k)`).
2. Every `ρ_k` is a separable density operator (`IsSeparable (prop5State hd k)`).
3. Every pair has zero expectation `(prop5Witness hd k * prop5State hd k).trace = 0`.
4. For any operator `H` and jump family `A : Fin m → Op d d`:
   `∑ k, trace(W_k * L(ρ_k)) = (2 (d^2 - 1))⁻¹ ∑_{α, k} trace([W_k, A_α]ᴴ [W_k, A_α])`. -/
theorem proposition_5_gksl_witness_identity {d m : ℕ} (hd : 2 ≤ d)
    (H : Op d d) (A : Fin m → Op d d) :
    (∀ k : Fin d × Fin d, IsBlockPositive (prop5Witness hd k)) ∧
    (∀ k : Fin d × Fin d, IsSeparable (prop5State hd k)) ∧
    (∀ k : Fin d × Fin d, (prop5Witness hd k * prop5State hd k).trace = 0) ∧
    (∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5State hd k)).trace =
      (((2 * (((d : ℂ) ^ 2 - 1)))⁻¹)) *
        ∑ α : Fin m, ∑ k : Fin d × Fin d,
          (((prop5Witness hd k * A α - A α * prop5Witness hd k)ᴴ *
            (prop5Witness hd k * A α - A α * prop5Witness hd k)).trace)) := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : ((d : ℂ) + 1) ≠ 0 := by
    have : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using this
  have hd_sq_sub1_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have hfac : (d : ℂ) ^ 2 - 1 = ((d : ℂ) - 1) * ((d : ℂ) + 1) := by ring
    rw [hfac]
    have hdm1 : (d : ℂ) - 1 ≠ 0 := by
      intro h0
      have h1 : (d : ℂ) = 1 := sub_eq_zero.mp h0
      have h2 : d = 1 := by exact_mod_cast h1
      omega
    exact mul_ne_zero hdm1 hd1_ne
  have hsqrt_sq : ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    have h1 : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hd_pos)]; simp
    rw [← mul_inv, h1]
  have hmaxEnt_u : IsUnitVec (maxEntVec d) := by
    simp only [IsUnitVec, vecNormSq, maxEntVec]
    rw [Fintype.sum_prod_type]
    have hRow : ∀ i : Fin d, ∑ j : Fin d, ‖if i = j then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0‖ ^ 2 =
        (d : ℝ)⁻¹ := fun i => by
      rw [Finset.sum_eq_single i]
      · simp [Real.sq_sqrt (le_of_lt hd_pos)]
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hRow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hd_pos)
  have hWeyl_u : ∀ k : Fin d × Fin d,
      IsUnitVec (matKron (weylMat d k.1 k.2) (1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ maxEntVec d) := by
    intro k
    have hUU : (matKron (weylMat d k.1 k.2) (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ *
        matKron (weylMat d k.1 k.2) (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp
        (matKron_mem_unitary ⟨weylMat d k.1 k.2, weylMat_mem_unitary d k.1 k.2⟩
          (1 : Matrix.unitaryGroup (Fin d) ℂ))
    have hdot : star (matKron (weylMat d k.1 k.2) 1 *ᵥ maxEntVec d) ⬝ᵥ
        (matKron (weylMat d k.1 k.2) 1 *ᵥ maxEntVec d) = 1 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU,
        Matrix.one_mulVec, star_dotProduct_self, show vecNormSq (maxEntVec d) = 1 from hmaxEnt_u,
        Complex.ofReal_one]
    rw [star_dotProduct_self] at hdot
    exact Complex.ofReal_eq_one.mp hdot
  have hTrP : ∀ k : Fin d × Fin d, (weylBellProj hd k).trace = 1 := fun k => by
    unfold weylBellProj
    rw [projVec_trace, show vecNormSq _ = 1 from hWeyl_u k, Complex.ofReal_one]
  -- Completeness `∑ k, weylBellProj hd k = 1` via `weyl_average`!
  have hSumP : ∑ k : Fin d × Fin d, weylBellProj hd k = 1 := by
    have hWeylProj : ∀ k : Fin d × Fin d,
        weylBellProj hd k =
          matKron (weylMat d k.1 k.2) (1 : Matrix (Fin d) (Fin d) ℂ) * projVec (maxEntVec d) *
            (matKron (weylMat d k.1 k.2) (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ :=
      fun k => (mul_projVec_mul_conjTranspose _ _).symm
    -- Compute directly entrywise using `weyl_average` on each `B`-block!
    ext ⟨a, b⟩ ⟨c, e⟩
    simp_rw [hWeylProj]
    simp only [Matrix.sum_apply, Matrix.one_apply, Prod.mk.injEq]
    have hEntry : ∀ k : Fin d × Fin d,
        ((matKron (weylMat d k.1 k.2) (1 : Matrix (Fin d) (Fin d) ℂ) * projVec (maxEntVec d) *
          (matKron (weylMat d k.1 k.2) (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ : Op d d)) (a, b) (c, e) =
        ((d : ℂ)⁻¹) * (weylMat d k.1 k.2 * Matrix.single b e (1 : ℂ) * (weylMat d k.1 k.2)ᴴ) a c := by
      intro k
      rw [mul_projVec_mul_conjTranspose]
      simp only [projVec_apply, Matrix.mulVec, dotProduct, matKron, Matrix.of_apply,
        Matrix.one_apply, maxEntVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply]
      have hMulVec : ∀ (r s : Fin d),
          ∑ x : Bip d d,
            weylMat d k.1 k.2 r x.1 * (if s = x.2 then (1 : ℂ) else 0) *
              (if x.1 = x.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) =
          weylMat d k.1 k.2 r s * ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
        intro r s
        rw [Finset.sum_eq_single (s, s)]
        · simp
        · intro x _ hx
          by_cases h1 : s = x.2
          · by_cases h2 : x.1 = x.2
            · exact absurd (Prod.ext (h2.trans h1.symm) h1.symm) hx
            · simp [h2]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hMulVec a b, hMulVec c e]
      have hRHS :
          ∑ x : Fin d, (∑ y : Fin d, weylMat d k.1 k.2 a y * (if b = y ∧ e = x then (1 : ℂ) else 0)) *
            star (weylMat d k.1 k.2 c x) =
          weylMat d k.1 k.2 a b * star (weylMat d k.1 k.2 c e) := by
        rw [Finset.sum_eq_single e]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro y _ hy; simp [hy.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          have hz : ∀ y : Fin d, (if b = y ∧ e = x then (1 : ℂ) else 0) = 0 := fun y => by
            simp [hx.symm]
          simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hRHS, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      calc weylMat d k.1 k.2 a b * ((Real.sqrt d : ℝ) : ℂ)⁻¹ *
            (star (weylMat d k.1 k.2 c e) * ((Real.sqrt d : ℝ) : ℂ)⁻¹)
          = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ *
            (weylMat d k.1 k.2 a b * star (weylMat d k.1 k.2 c e)) := by ring
        _ = (d : ℂ)⁻¹ * (weylMat d k.1 k.2 a b * star (weylMat d k.1 k.2 c e)) := by rw [hsqrt_sq]
    simp_rw [hEntry, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    have hAvg := weyl_average (by omega : 1 ≤ d) (Matrix.single b e (1 : ℂ))
    have hScale := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (((d * d : ℕ) : ℂ) • M) a c) hAvg
    have hdd_ne : ((d * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [smul_smul, mul_inv_cancel₀ hdd_ne, one_smul] at hScale
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hScale
    rw [hScale]
    have hTrSingle : (Matrix.single b e (1 : ℂ)).trace = if b = e then 1 else 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
      by_cases hbe : b = e
      · subst hbe
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hbe, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        have : ¬ (b = x ∧ e = x) := fun ⟨h1, h2⟩ => hbe (h1.trans h2.symm)
        simp [this]
    rw [hTrSingle, Nat.cast_mul]
    by_cases hac : a = c <;> by_cases hbe : b = e <;> simp [hac, hbe]
  -- Part 1: Block positivity of `prop5Witness hd k`!
  have hBP : ∀ k : Fin d × Fin d, IsBlockPositive (prop5Witness hd k) := by
    intro k
    refine ⟨?_, fun x y => ?_⟩
    · change (prop5Witness hd k)ᴴ = prop5Witness hd k
      unfold prop5Witness weylBellProj
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, (projVec_isHermitian _).eq]
      simp
    · unfold prop5Witness
      have h2le : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hFacPos : (0 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) :=
        div_nonneg (by linarith) (le_of_lt hd_pos)
      have hFacC : (((d : ℂ) - 1) / (d : ℂ)) = ((((d : ℝ) - 1) / (d : ℝ) : ℝ) : ℂ) := by
        simp
      rw [hFacC, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      refine mul_nonneg hFacPos ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero, star_dotProduct_self, Complex.ofReal_re,
        vecKron_normSq]
      -- Bound `Re ⟨x ⊗ y, P_k (x ⊗ y)⟩ ≤ (1/d) * vecNormSq x * vecNormSq y` by Cauchy-Schwarz!
      let x' : Fin d → ℂ := (weylMat d k.1 k.2)ᴴ *ᵥ x
      have hx'_norm : vecNormSq x' = vecNormSq x := by
        have hUU : weylMat d k.1 k.2 * (weylMat d k.1 k.2)ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (weylMat_mem_unitary d k.1 k.2)
        have hdot : star x' ⬝ᵥ x' = star x ⬝ᵥ x := by
          simp only [x', Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.conjTranspose_conjTranspose, hUU, Matrix.one_mulVec]
        rw [star_dotProduct_self, star_dotProduct_self] at hdot
        exact Complex.ofReal_injective hdot
      have hOverlap : (star (vecKron x y) ⬝ᵥ weylBellProj hd k *ᵥ vecKron x y).re =
          (d : ℝ)⁻¹ * ‖∑ j : Fin d, star (x' j) * star (y j)‖ ^ 2 := by
        dsimp only [weylBellProj]
        rw [projVec_mulVec, dotProduct_smul, smul_eq_mul]
        have hInner : star (vecKron x y) ⬝ᵥ (matKron (weylMat d k.1 k.2) 1 *ᵥ maxEntVec d) =
            ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ∑ j : Fin d, star (x' j) * star (y j) := by
          rw [Matrix.dotProduct_mulVec]
          have hMul : star (vecKron x y) ᵥ* matKron (weylMat d k.1 k.2) 1 =
              star (vecKron x' y) := by
            ext ⟨i, j⟩
            simp only [Matrix.vecMul, dotProduct, Pi.star_apply, vecKron, matKron, Matrix.of_apply,
              Matrix.one_apply, x', Matrix.mulVec, Matrix.conjTranspose_apply, star_mul', star_sum,
              star_star]
            rw [Fintype.sum_prod_type]
            have h1 : ∀ r : Fin d,
                ∑ s : Fin d, star (x r) * star (y s) * (weylMat d k.1 k.2 r i * if s = j then 1 else 0) =
                star (x r) * weylMat d k.1 k.2 r i * star (y j) := fun r => by
              rw [Finset.sum_eq_single j]
              · simp; ring
              · intro s _ hs; simp [hs]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [h1, ← Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hMul]
          simp only [dotProduct, Pi.star_apply, vecKron, maxEntVec, star_mul']
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp; ring
          · intro s _ hs; simp [hs.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hConj : star (matKron (weylMat d k.1 k.2) 1 *ᵥ maxEntVec d) ⬝ᵥ vecKron x y =
            star (star (vecKron x y) ⬝ᵥ (matKron (weylMat d k.1 k.2) 1 *ᵥ maxEntVec d)) := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
          refine Finset.sum_congr rfl fun p _ => mul_comm _ _
        rw [hConj, hInner, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re, norm_mul, mul_pow, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hd_pos)]
      rw [hOverlap]
      -- Cauchy-Schwarz: `‖∑ j, star (x' j) * star (y j)‖^2 ≤ vecNormSq x' * vecNormSq y`!
      have hCS : ‖∑ j : Fin d, star (x' j) * star (y j)‖ ^ 2 ≤ vecNormSq x' * vecNormSq y := by
        have h1 : ‖∑ j : Fin d, star (x' j) * star (y j)‖ ≤ ∑ j : Fin d, ‖x' j‖ * ‖y j‖ := by
          calc ‖∑ j : Fin d, star (x' j) * star (y j)‖
              ≤ ∑ j : Fin d, ‖star (x' j) * star (y j)‖ := norm_sum_le _ _
            _ = ∑ j : Fin d, ‖x' j‖ * ‖y j‖ := by
                refine Finset.sum_congr rfl fun j _ => by simp
        have h2 : (∑ j : Fin d, ‖x' j‖ * ‖y j‖) ^ 2 ≤
            (∑ j : Fin d, ‖x' j‖ ^ 2) * (∑ j : Fin d, ‖y j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖x' j‖) (fun j => ‖y j‖)
        calc ‖∑ j : Fin d, star (x' j) * star (y j)‖ ^ 2
            ≤ (∑ j : Fin d, ‖x' j‖ * ‖y j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ vecNormSq x' * vecNormSq y := h2
      rw [hx'_norm] at hCS
      have hMul : (d : ℝ) * ((d : ℝ)⁻¹ * ‖∑ j : Fin d, star (x' j) * star (y j)‖ ^ 2) ≤
          vecNormSq x * vecNormSq y := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hd_pos), one_mul]
        exact hCS
      linarith
  -- Part 2: Separability of `prop5State hd k` via `z3PhaseAvg_eq`!
  have hSep : ∀ k : Fin d × Fin d, IsSeparable (prop5State hd k) := by
    intro k
    have hBaseCone : IsSeparableCone ((1 : Op d d) + (d : ℂ) • projVec (maxEntVec d)) := by
      let s : Fin (min d d) → ℝ := fun _ => (Real.sqrt d)⁻¹
      have hs_nn : ∀ i : Fin (min d d), 0 ≤ s i := fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hZ3 := z3PhaseAvg_eq hs_nn
      have hDiagVec : schmidtDiagVec s = maxEntVec d := by
        ext ⟨a, b⟩
        simp only [schmidtDiagVec, maxEntVec, s]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
          simp [hab, hne]
      rw [hDiagVec] at hZ3
      have hDecomp :
          (1 : Op d d) + (d : ℂ) • projVec (maxEntVec d) =
          (d : ℂ) • z3PhaseAvg s +
            ∑ j : Fin d, projVec (vecKron (Pi.single (M := fun _ => ℂ) j (1 : ℂ))
              (Pi.single (M := fun _ => ℂ) j (1 : ℂ))) := by
        rw [hZ3]
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
          Matrix.sum_apply, projVec_apply, vecKron, Pi.single_apply, smul_eq_mul, Prod.mk.injEq]
        have hDiagSum :
            ∑ j : Fin d, (if a = j then (1 : ℂ) else 0) * (if b = j then 1 else 0) *
              star ((if c = j then (1 : ℂ) else 0) * (if e = j then 1 else 0)) =
            if a = b ∧ a = c ∧ b = e then 1 else 0 := by
          by_cases hab : a = b
          · subst hab
            rw [Finset.sum_eq_single a]
            · by_cases hac : a = c <;> by_cases hae : a = e <;> simp [hac, hae, eq_comm]
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hab, false_and, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases haj : a = j
            · subst haj; simp [Ne.symm hab]
            · simp [haj]
        rw [hDiagSum]
        by_cases heq : a = c ∧ b = e
        · rcases heq with ⟨rfl, rfl⟩
          by_cases hab : a = b
          · subst hab; simp; ring
          · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
            have hlt : a.val ≠ b.val ∧ a.val < min d d ∧ b.val < min d d :=
              ⟨hne, lt_min a.isLt a.isLt, lt_min b.isLt b.isLt⟩
            rw [dite_eq_left hlt]
            simp only [and_self, hab, ↓reduceIte, false_and, add_zero, s]
            have hDsq : (d : ℂ) * (((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ : ℝ) : ℂ) = 1 := by
              push_cast; rw [hsqrt_sq, mul_inv_cancel₀ hd_ne]
            linear_combination -hDsq
        · simp only [heq, and_false, ↓reduceIte, add_zero, zero_add]
      rw [hDecomp]
      exact isSeparableCone_add
        (isSeparableCone_smul (le_of_lt hd_pos) (z3PhaseAvg_isSeparableCone s))
        (isSeparableCone_sum Finset.univ fun j _ => isSeparableCone_projVec_kron _ _)
    have hWeylCone : IsSeparableCone ((1 : Op d d) + (d : ℂ) • weylBellProj hd k) := by
      have hUU : matKron (weylMat d k.1 k.2) (1 : Matrix (Fin d) (Fin d) ℂ) *
          (matKron (weylMat d k.1 k.2) (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
          (matKron_mem_unitary ⟨weylMat d k.1 k.2, weylMat_mem_unitary d k.1 k.2⟩
            (1 : Matrix.unitaryGroup (Fin d) ℂ))
      have hEq : (1 : Op d d) + (d : ℂ) • weylBellProj hd k =
          matKron (weylMat d k.1 k.2) 1 * ((1 : Op d d) + (d : ℂ) • projVec (maxEntVec d)) *
            (matKron (weylMat d k.1 k.2) 1)ᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, Matrix.mul_smul, Matrix.smul_mul]
        congr 2
        exact (mul_projVec_mul_conjTranspose _ _).symm
      rw [hEq]
      exact isSeparableCone_conj_local (weylMat d k.1 k.2) 1 hBaseCone
    have hCone : IsSeparableCone (prop5State hd k) := by
      unfold prop5State
      have hnn : (0 : ℝ) ≤ ((d * (d + 1) : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have hEqC : (((d * (d + 1) : ℕ) : ℂ)⁻¹) = ((((d * (d + 1) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
        simp
      rw [hEqC]
      exact isSeparableCone_smul hnn hWeylCone
    refine ⟨⟨isSeparableCone_posSemidef hCone, ?_⟩, hCone⟩
    unfold prop5State
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
      Fintype.card_prod, Fintype.card_fin, hTrP k]
    simp only [smul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hd_ne, hd1_ne]
  -- Part 3: Zero witness expectation `(W_k * ρ_k).trace = 0`!
  have hZeroExp : ∀ k : Fin d × Fin d, (prop5Witness hd k * prop5State hd k).trace = 0 := by
    intro k
    unfold prop5Witness prop5State
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul]
    have hPsq : weylBellProj hd k * weylBellProj hd k = weylBellProj hd k :=
      projVec_sq_of_unit (hWeyl_u k)
    have hProd :
        ((1 : Op d d) - (d : ℂ) • weylBellProj hd k) * ((1 : Op d d) + (d : ℂ) • weylBellProj hd k) =
        (1 : Op d d) - ((d : ℂ) ^ 2) • weylBellProj hd k := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hPsq]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hProd, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, Fintype.card_prod,
      Fintype.card_fin, hTrP k]
    simp only [smul_eq_mul, mul_one, Nat.cast_mul]
    ring
  -- Part 4: Exact GKSL witness-state commutator identity!
  refine ⟨hBP, hSep, hZeroExp, ?_⟩
  have hρ_from_W : ∀ k : Fin d × Fin d,
      prop5State hd k =
        ((2 : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) • (1 : Op d d) -
        (((d : ℂ) ^ 2 - 1)⁻¹) • prop5Witness hd k := by
    intro k
    unfold prop5State prop5Witness
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hd_ne, hd1_ne, hd_sq_sub1_ne]
    ring
  have hSumW : ∑ k : Fin d × Fin d, prop5Witness hd k =
      (((d : ℂ) - 1) ^ 2) • (1 : Op d d) := by
    simp only [prop5Witness, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Finset.smul_sum, hSumP]
    ext p q
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, Nat.cast_mul]
    by_cases hpq : p = q <;> simp [hpq]
    field_simp [hd_ne]
  have hSumWsq : ∑ k : Fin d × Fin d, prop5Witness hd k * prop5Witness hd k =
      (2 * ((d : ℂ) - 1) ^ 3 / (d : ℂ)) • (1 : Op d d) := by
    have hTerm : ∀ k : Fin d × Fin d,
        prop5Witness hd k * prop5Witness hd k =
        ((((d : ℂ) - 1) / (d : ℂ)) ^ 2) •
          ((1 : Op d d) + ((d : ℂ) ^ 2 - 2 * (d : ℂ)) • weylBellProj hd k) := by
      intro k
      unfold prop5Witness
      have hPsq : weylBellProj hd k * weylBellProj hd k = weylBellProj hd k :=
        projVec_sq_of_unit (hWeyl_u k)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
      congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hPsq]
      ext p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp_rw [hTerm, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Finset.smul_sum, hSumP]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Nat.cast_mul]
    by_cases hpq : p = q <;> simp [hpq]
    field_simp [hd_ne]
    ring
  have hWH : ∀ k : Fin d × Fin d, (prop5Witness hd k).IsHermitian := fun k => (hBP k).1
  -- Expand `∑ k, trace(W_k * L(ρ_k))` using `hρ_from_W`:
  have hRewrite :
      ∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5State hd k)).trace =
      -(((d : ℂ) ^ 2 - 1)⁻¹) *
        ∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5Witness hd k)).trace := by
    calc ∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5State hd k)).trace
        = ∑ k : Fin d × Fin d,
            (((2 : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) * (prop5Witness hd k * gkslGenerator H A 1).trace -
              (((d : ℂ) ^ 2 - 1)⁻¹) *
                (prop5Witness hd k * gkslGenerator H A (prop5Witness hd k)).trace) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hρ_from_W k, map_sub, map_smul, map_smul, Matrix.mul_sub, Matrix.mul_smul,
              Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
              smul_eq_mul, smul_eq_mul]
      _ = ((2 : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) *
            ((∑ k : Fin d × Fin d, prop5Witness hd k) * gkslGenerator H A 1).trace -
          (((d : ℂ) ^ 2 - 1)⁻¹) *
            ∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5Witness hd k)).trace := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Matrix.trace_sum,
              ← Finset.sum_mul]
      _ = -(((d : ℂ) ^ 2 - 1)⁻¹) *
            ∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5Witness hd k)).trace := by
            rw [hSumW, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, gkslGenerator_trace,
              smul_zero, mul_zero, zero_sub, neg_mul]
  rw [hRewrite]
  -- Single-jump algebraic identity:
  -- `trace(W * (A W Aᴴ - 1/2 {Aᴴ A, W})) = -1/2 trace([W, A]ᴴ [W, A]) + 1/2 trace(W^2 (A Aᴴ - Aᴴ A))`
  have hSingleJump : ∀ (W B : Op d d), W.IsHermitian →
      (W * (B * W * Bᴴ - ((2 : ℂ)⁻¹) • (Bᴴ * B * W + W * (Bᴴ * B)))).trace =
      -((2 : ℂ)⁻¹) * ((W * B - B * W)ᴴ * (W * B - B * W)).trace +
        ((2 : ℂ)⁻¹) * (W * W * (B * Bᴴ - Bᴴ * B)).trace := by
    intro W B hW
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW.eq,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_add, smul_eq_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub]
    have h1 : (Bᴴ * W * (W * B)).trace = (W * W * (B * Bᴴ)).trace :=
      calc (Bᴴ * W * (W * B)).trace
          = (B * (Bᴴ * W) * W).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
        _ = ((B * Bᴴ) * (W * W)).trace := by simp only [Matrix.mul_assoc]
        _ = (W * W * (B * Bᴴ)).trace := Matrix.trace_mul_comm _ _
    have h2 : (W * Bᴴ * (B * W)).trace = (W * W * (Bᴴ * B)).trace :=
      calc (W * Bᴴ * (B * W)).trace
          = (W * (Bᴴ * B * W)).trace := by simp only [Matrix.mul_assoc]
        _ = (Bᴴ * B * W * W).trace := Matrix.trace_mul_comm _ _
        _ = ((Bᴴ * B) * (W * W)).trace := by simp only [Matrix.mul_assoc]
        _ = (W * W * (Bᴴ * B)).trace := Matrix.trace_mul_comm _ _
    have h3 : (Bᴴ * W * (B * W)).trace = (W * (B * W * Bᴴ)).trace :=
      calc (Bᴴ * W * (B * W)).trace
          = (Bᴴ * (W * B * W)).trace := by simp only [Matrix.mul_assoc]
        _ = (W * B * W * Bᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (W * (B * W * Bᴴ)).trace := by simp only [Matrix.mul_assoc]
    have h4 : (W * Bᴴ * (W * B)).trace = (W * (B * W * Bᴴ)).trace := by
      rw [Matrix.trace_mul_comm (W * Bᴴ)]
      simp only [Matrix.mul_assoc]
    have h5 : (W * (Bᴴ * B * W)).trace = (W * W * (Bᴴ * B)).trace := by
      rw [Matrix.trace_mul_comm W, Matrix.mul_assoc, Matrix.trace_mul_comm]
    have h6 : (W * (W * (Bᴴ * B))).trace = (W * W * (Bᴴ * B)).trace := by
      rw [Matrix.mul_assoc]
    rw [h1, h2, h3, h4, h5, h6]
    ring
  have hInner :
      ∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5Witness hd k)).trace =
      -((2 : ℂ)⁻¹) * ∑ α : Fin m, ∑ k : Fin d × Fin d,
        ((prop5Witness hd k * A α - A α * prop5Witness hd k)ᴴ *
          (prop5Witness hd k * A α - A α * prop5Witness hd k)).trace := by
    have hTerm : ∀ k : Fin d × Fin d,
        (prop5Witness hd k * gkslGenerator H A (prop5Witness hd k)).trace =
        ∑ α : Fin m,
          (-((2 : ℂ)⁻¹) * ((prop5Witness hd k * A α - A α * prop5Witness hd k)ᴴ *
            (prop5Witness hd k * A α - A α * prop5Witness hd k)).trace +
            ((2 : ℂ)⁻¹) * (prop5Witness hd k * prop5Witness hd k *
              (A α * (A α)ᴴ - (A α)ᴴ * A α)).trace) := by
      intro k
      simp only [gkslGenerator, Nat.cast_ofNat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add,
        Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum]
      have hH0 : (prop5Witness hd k * ((-Complex.I) • (H * prop5Witness hd k - prop5Witness hd k * H))).trace = 0 := by
        rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
          ← Matrix.mul_assoc, Matrix.trace_mul_comm (prop5Witness hd k), Matrix.mul_assoc,
          sub_self, smul_zero]
      rw [hH0, zero_add]
      refine Finset.sum_congr rfl fun α _ => hSingleJump (prop5Witness hd k) (A α) (hWH k)
    simp_rw [hTerm]
    rw [Finset.sum_comm]
    have hPerAlpha : ∀ α : Fin m,
        ∑ k : Fin d × Fin d,
          (-((2 : ℂ)⁻¹) * ((prop5Witness hd k * A α - A α * prop5Witness hd k)ᴴ *
            (prop5Witness hd k * A α - A α * prop5Witness hd k)).trace +
            ((2 : ℂ)⁻¹) * (prop5Witness hd k * prop5Witness hd k *
              (A α * (A α)ᴴ - (A α)ᴴ * A α)).trace) =
        -((2 : ℂ)⁻¹) * ∑ k : Fin d × Fin d,
          ((prop5Witness hd k * A α - A α * prop5Witness hd k)ᴴ *
            (prop5Witness hd k * A α - A α * prop5Witness hd k)).trace := by
      intro α
      have hZero2 : ∑ k : Fin d × Fin d,
          (prop5Witness hd k * prop5Witness hd k * (A α * (A α)ᴴ - (A α)ᴴ * A α)).trace = 0 := by
        rw [← Matrix.trace_sum, ← Finset.sum_mul, hSumWsq, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm (A α) (A α)ᴴ, sub_self,
          smul_zero]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hZero2, mul_zero, add_zero]
    simp_rw [hPerAlpha, ← Finset.mul_sum]
  rw [hInner]
  rw [← mul_assoc]
  congr 1
  field_simp [hd_sq_sub1_ne]

/-! ### 5. Non-Vacuity Witnesses (`dA = dB = 2`) -/

/-- Non-vacuity check 1: a concrete time-dependent `2 × 2` local unitary dynamics
`t ↦ (diag(1, e^{it}) ⊗ I_2) · (diag(1, e^{it}) ⊗ I_2)ᴴ` satisfies all hypotheses of
Theorem 1 and exhibits no finite-time disentanglement. -/
theorem nonvacuity_local_unitary_2x2 :
    ∃ Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2),
      (∀ X, Continuous fun t => Λ t X) ∧
      (∀ t, IsCPTP (Λ t)) ∧
      Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id ∧
      NoFiniteTimeDisentanglement Λ := by
  let UA : Set.Ici (0 : ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
    Matrix.diagonal fun i : Fin 2 => if i = 0 then 1 else Complex.exp (Complex.I * (t.1 : ℂ))
  have hUA_u : ∀ t, UA t ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun t => by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [UA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [← Complex.exp_conj, ← Complex.exp_add, Complex.conj_I]
  let Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2) := fun t =>
    unitaryConj ⟨matKron (UA t) 1, matKron_mem_unitary ⟨UA t, hUA_u t⟩ 1⟩
  have hCont : ∀ X, Continuous fun t => Λ t X := by
    intro X
    have hUA_cont : Continuous UA := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous fun t : Set.Ici (0 : ℝ) =>
        if i = j then (if i = 0 then 1 else Complex.exp (Complex.I * (t.1 : ℂ))) else 0
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        by_cases hi0 : i = 0
        · simp [hi0]; exact continuous_const
        · simp only [hi0, ↓reduceIte]
          exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtypeVal))
      · simp [hij]; exact continuous_const
    have hK_cont : Continuous fun t => matKron (UA t) (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      continuous_pi fun r => continuous_pi fun s =>
        ((continuous_apply s.1).comp ((continuous_apply r.1).comp hUA_cont)).mul continuous_const
    have hKH_cont : Continuous fun t => (matKron (UA t) (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ :=
      continuous_pi fun r => continuous_pi fun s =>
        continuous_star.comp ((continuous_apply r).comp ((continuous_apply s).comp hK_cont))
    exact (hK_cont.mul continuous_const).mul hKH_cont
  have hCPTP : ∀ t, IsCPTP (Λ t) := fun t => IsCPTP.unitaryConj _
  have hInit : Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id := by
    have h1 : UA ⟨0, Set.mem_Ici.mpr le_rfl⟩ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [UA]
    ext X p q
    change (matKron (UA ⟨0, Set.mem_Ici.mpr le_rfl⟩) (1 : Matrix (Fin 2) (Fin 2) ℂ) * X *
      (matKron (UA ⟨0, Set.mem_Ici.mpr le_rfl⟩) (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) p q = X p q
    rw [h1, matKron_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  refine ⟨Λ, hCont, hCPTP, hInit, ?_⟩
  rw [theorem_1_no_ftd_iff_local_unitary le_rfl le_rfl Λ hCont hCPTP hInit]
  intro t
  exact ⟨⟨UA t, hUA_u t⟩, 1, rfl⟩

/-- Non-vacuity check 2: the concrete continuous `2 × 2` depolarizing channel
`Λ_t(X) = e^{-t} X + (1 - e^{-t}) (trace X / 4) I_4` is CPTP with `Λ_0 = id`,
and explicitly disentangles the entangled Bell state `projVec bell0` on `(2, 3)`. -/
theorem nonvacuity_depolarizing_ftd_2x2 :
    ∃ Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2),
      (∀ X, Continuous fun t => Λ t X) ∧
      (∀ t, IsCPTP (Λ t)) ∧
      Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id ∧
      ¬ NoFiniteTimeDisentanglement Λ := by
  let Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2) := fun t =>
    { toFun := fun X =>
        ((Real.exp (-t.1) : ℝ) : ℂ) • X +
        (((1 - Real.exp (-t.1) : ℝ) : ℂ) * X.trace) • maxMixed 2 2
      map_add' := fun X Y => by
        rw [smul_add, Matrix.trace_add, mul_add, add_smul]
        abel
      map_smul' := fun c X => by
        simp only [RingHom.id_apply, smul_add, smul_smul, Matrix.trace_smul, smul_eq_mul]
        congr 1
        · congr 1; ring
        · congr 1; ring }
  have hCont : ∀ X, Continuous fun t => Λ t X := fun X => by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    change Continuous fun t : Set.Ici (0 : ℝ) =>
      ((Real.exp (-t.1) : ℝ) : ℂ) * X p q +
      (((1 - Real.exp (-t.1) : ℝ) : ℂ) * X.trace) * maxMixed 2 2 p q
    have hExp : Continuous fun t : Set.Ici (0 : ℝ) => Real.exp (-t.1) :=
      Real.continuous_exp.comp (continuous_subtypeVal.neg)
    exact ((Complex.continuous_ofReal.comp hExp).mul continuous_const).add
      (((Complex.continuous_ofReal.comp (continuous_const.sub hExp)).mul continuous_const).mul
        continuous_const)
  have hCPTP : ∀ t : Set.Ici (0 : ℝ), IsCPTP (Λ t) := by
    intro t
    have he_pos : 0 ≤ Real.exp (-t.1) := Real.exp_nonneg _
    have he_le1 : Real.exp (-t.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp t.2])
    constructor
    · -- Express the depolarizing map as a nonnegative linear combination of `id` and Weyl conjugations
      have hEq : Λ t =
          ((Real.exp (-t.1) : ℝ) : ℂ) • (LinearMap.id : Op 2 2 →ₗ[ℂ] Op 2 2) +
          ((((1 - Real.exp (-t.1)) / 16 : ℝ) : ℂ)) •
            ∑ g : BipWeylIdx 2 2, conjMap (bipWeylUnitary (by omega) (by omega) g).1 := by
        ext X p q
        have hAvg := bip_shift_clock_average (dA := 2) (dB := 2) (by omega) (by omega) X
        have hRHS :
            ((((1 - Real.exp (-t.1)) / 16 : ℝ) : ℂ)) •
              (∑ g : BipWeylIdx 2 2,
                (bipWeylUnitary (by omega) (by omega) g).1 * X *
                  (bipWeylUnitary (by omega) (by omega) g).1ᴴ) =
            (((1 - Real.exp (-t.1) : ℝ) : ℂ) * X.trace) • maxMixed 2 2 := by
          have h16 : ((((1 - Real.exp (-t.1)) / 16 : ℝ) : ℂ)) =
              ((1 - Real.exp (-t.1) : ℝ) : ℂ) * ((((2 * 2) * (2 * 2) : ℕ) : ℂ)⁻¹) := by
            push_cast; ring
          rw [h16, ← smul_smul, hAvg, smul_smul]
          unfold maxMixed
          rw [smul_smul]
          congr 1
          push_cast; ring
        simp only [Λ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
          LinearMap.sum_apply, conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
          Matrix.smul_apply, Matrix.sum_apply]
        have := congrFun (congrFun hRHS p) q
        simpa [Matrix.smul_apply, Matrix.sum_apply] using congrArg (((Real.exp (-t.1) : ℝ) : ℂ) * X p q + ·) this.symm
      rw [hEq]
      refine (IsCompletelyPositive.id.smul_real he_pos).add ?_
      refine (IsCompletelyPositive.sum Finset.univ fun g _ =>
        IsCompletelyPositive.conjMap _).smul_real ?_
      linarith
    · intro X
      change (((Real.exp (-t.1) : ℝ) : ℂ) • X +
        (((1 - Real.exp (-t.1) : ℝ) : ℂ) * X.trace) • maxMixed 2 2).trace = X.trace
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        maxMixed_trace (by omega) (by omega)]
      simp only [smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
      ring
  have hInit : Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id := by
    ext X p q
    simp [Λ]
  refine ⟨Λ, hCont, hCPTP, hInit, ?_⟩
  -- Exhibit finite-time disentanglement of `projVec bell0` on `(2, 3)`!
  intro hNoFTD
  let ρ : Op 2 2 := projVec (bell0 2 2 le_rfl le_rfl)
  have hρM2 : IsM2 le_rfl le_rfl ρ := by
    refine ⟨1, 1, ?_⟩
    simp only [OneMemClass.coe_one]
    rw [matKron_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  have hρEnt : IsEntangled ρ := isEntangled_of_isM2 le_rfl le_rfl hρM2
  refine hNoFTD ⟨ρ, 2, 3, hρEnt, by norm_num, by norm_num, ?_⟩
  intro t ht2 _
  have he_lt : Real.exp (-t.1) < 1 / 3 := by
    have h3 : (3 : ℝ) < Real.exp 2 := by
      have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      linarith
    have h1 : Real.exp (-t.1) < Real.exp (-2) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-2) < 1 / 3 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr h3
    linarith
  have he_pos : 0 < Real.exp (-t.1) := Real.exp_pos _
  -- Write `Λ t ρ = (3 e^{-t}) • whiteNoiseMix ρ + (1 - 3 e^{-t}) • maxMixed 2 2` (convex sum of separable states!)
  have hDecomp : Λ t ρ =
      ((3 * Real.exp (-t.1) : ℝ) : ℂ) • whiteNoiseMix ρ +
      ((1 - 3 * Real.exp (-t.1) : ℝ) : ℂ) • maxMixed 2 2 := by
    change ((Real.exp (-t.1) : ℝ) : ℂ) • ρ +
      (((1 - Real.exp (-t.1) : ℝ) : ℂ) * ρ.trace) • maxMixed 2 2 = _
    rw [hρEnt.1.2, mul_one]
    unfold whiteNoiseMix maxMixed
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
    push_cast
    ring
  refine ⟨(hCPTP t).preserves_densityOp hρEnt.1, ?_⟩
  rw [hDecomp]
  have hW_sep : IsSeparableCone (whiteNoiseMix ρ) :=
    (whiteNoiseMix_isSeparable le_rfl le_rfl hρEnt.1).2
  have hM_sep : IsSeparableCone (maxMixed 2 2) := by
    rcases maxMixed_isInteriorSeparable (dA := 2) (dB := 2) (by omega) (by omega) with ⟨_, _, hMem⟩
    exact interior_subset (s := sepStatesSet 2 2) hMem
  exact isSeparableCone_add
    (isSeparableCone_smul (by linarith) hW_sep)
    (isSeparableCone_smul (by linarith) hM_sep)

end DrumondTerraCunha
