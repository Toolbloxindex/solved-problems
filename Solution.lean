module

public import LetellierNam

/-!
# The first-row criterion for full support and Steinberg vanishing in unipotent tensor squares

This module proves the five theorems matching `Challenge.lean`, backed by the complete
`LetellierNam` formalization of [the manuscript](https://doi.org/10.5281/zenodo.24988303).
-/

@[expose] public section

open LetellierNam

/-- Unconditional root-multiplicity positivity criterion: for every `μ, τ ⊢ n` with
`μ₁ ≤ ⌈n/2⌉`, setting `r = τ.evenPairCount` and `s = τ.oddColCount` satisfies `2r + s = n`
and makes `(M_μ(r, s) ⊗ M_μ(r, s) ⊗ M_τ(r, s))^W` nontrivial. -/
theorem letellier_nam_root_criterion {n : ℕ} (μ τ : Part n) (hμ : μ.firstRow ≤ ceilHalf n) :
    ∃ hrs : 2 * τ.evenPairCount + τ.oddColCount = n,
      Nontrivial (TripleWInv μ τ τ.evenPairCount τ.oddColCount hrs) :=
  ⟨Part.two_mul_evenPairCount_add_oddColCount τ, root_criterion_holds μ τ hμ⟩

/-- Unconditional parabolic Steinberg vanishing: for every finite field `F` and partitions
`lam, ν ⊢ n` with `lam₁ + ν₁ ≥ n + 2`, `⟨π_lam · π_ν, St_G⟩_G = 0`. -/
theorem letellier_nam_parabolic_steinberg_vanishing {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (lam ν : Part n) (hsum : n + 2 ≤ lam.firstRow + ν.firstRow) :
    charInner (fun g => permCharFlag F n lam g * permCharFlag F n ν g)
      (steinbergChar F n) = 0 :=
  parabolic_tensor_steinberg_zero lam ν hsum

/-- Steinberg vanishing for unipotent tensor squares: if `μ₁ > ⌈n/2⌉`, then
`⟨U^μ ⊗ U^μ, St_G⟩_G = 0`. -/
theorem letellier_nam_steinberg_vanishing {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (sys : UnipotentSystem F n) (μ : Part n) (hμ : ceilHalf n < μ.firstRow) :
    charInner (fun g => sys.U μ g * sys.U μ g) (sys.U (Part.colPart n)) = 0 :=
  theorem1_steinberg_vanishing sys μ hμ

/-- Letellier-Nam Conjectures 1.2 and 4.1: for every finite field `F`, `n`, unipotent character
system `sys`, and `μ ⊢ n`, `U^μ ⊗ U^μ` contains every unipotent character if and only if
`μ₁ ≤ ⌈n/2⌉`. -/
theorem letellier_nam_conjectures_1_2_and_4_1 {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (sys : UnipotentSystem F n) (μ : Part n) :
    μ.firstRow ≤ ceilHalf n ↔
      ∀ τ : Part n, 0 < (charInner (fun g => sys.U μ g * sys.U μ g) (sys.U τ)).re :=
  LetellierNam.letellier_nam_conjectures_1_2_and_4_1 sys μ

/-- Unconditional non-vacuity witness: every finite field `F` admits an explicit
`UnipotentSystem F 2`. -/
theorem letellier_nam_unipotent_system_nonempty_two (F : Type*) [Field F] [Fintype F] :
    Nonempty (UnipotentSystem F 2) :=
  ⟨unipotentSystem_two F⟩

#print axioms letellier_nam_root_criterion
#print axioms letellier_nam_parabolic_steinberg_vanishing
#print axioms letellier_nam_steinberg_vanishing
#print axioms _root_.letellier_nam_conjectures_1_2_and_4_1
#print axioms letellier_nam_unipotent_system_nonempty_two
