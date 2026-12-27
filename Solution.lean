module

public import ChristandlPPT2

/-!
# Open-Neighborhood Clifford-Symplectic Theorems for Christandl's Complex PPT^2 Conjecture in Dimension Four

Proofs of the five main statements exported by `Challenge.lean`, backed by the
complete `ChristandlPPT2` library.
-/

@[expose] public section

open ChristandlPPT2
open scoped Matrix BigOperators ComplexOrder

/-- Lemmas 1.4-1.5, Theorem D, and Corollary 1.7: singular-marginal Clifford matrix-ball
inequality, master operator-ball separability criterion, universal `m`-dimensional
reduction-map PPT ball, and qubit-wire `PPT^2` in arbitrary outer dimensions. -/
theorem christandl_lemmas_and_reduction_ball :
    (∀ {d : ℕ} (F₀ : Mat d) (F : Fin 5 → Mat d),
      F₀.IsHermitian → (∀ k, (F k).IsHermitian) →
      (kron F₀ 1 + ∑ k : Fin 5, kron (F k) (gamma k)).PosSemidef →
      ∃ hF0 : F₀.PosSemidef,
        (∀ k v, F₀ *ᵥ v = 0 → F k *ᵥ v = 0) ∧
        LoewnerLE (∑ k : Fin 5, F k * psdPinv F₀ hF0 * F k) F₀) ∧
    (∀ {dA dB m : ℕ} (P : Mat dA) (Q : Mat dB) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
      (A : Fin m → Mat dA) (B : Fin m → Mat dB),
      (∀ k, (A k).IsHermitian) → (∀ k, (B k).IsHermitian) →
      (∀ k v, P *ᵥ v = 0 → A k *ᵥ v = 0) → (∀ k v, Q *ᵥ v = 0 → B k *ᵥ v = 0) →
      ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → α * β ≤ 1 →
      LoewnerLE (∑ k : Fin m, A k * psdPinv P hP * A k) (α • P) →
      LoewnerLE (∑ k : Fin m, B k * psdPinv Q hQ * B k) (β • Q) →
      IsSeparable (kron P Q + ∑ k : Fin m, kron (A k) (B k))) ∧
    (∀ {d m : ℕ}, 0 < m → ∀ (C : BiMat d m), C.PosSemidef → (partialTransposeB C).PosSemidef →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = m * m - 1 →
      ∀ (B : ι → Mat m), (∀ α, (B α).IsHermitian) → (∀ α, (B α).trace = 0) →
      (∀ α β, (B α * B β).trace = if α = β then (m : ℂ) else 0) →
      ∃ hF0 : (partialTraceB C).PosSemidef,
        let A : ι → Mat d := fun α => partialTraceB (C * kron 1 (B α))
        (∀ α v, partialTraceB C *ᵥ v = 0 → A α *ᵥ v = 0) ∧
        LoewnerLE (∑ α : ι, A α * psdPinv (partialTraceB C) hF0 * A α)
          (((m : ℝ) - 1) • partialTraceB C)) ∧
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 2) (Φ₂ : Mat 2 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ → IsEntanglementBreaking (Φ₂.comp Φ₁)) :=
  ⟨fun F₀ F hH0 hHk hρ => lemma1_clifford_ball F₀ F hH0 hHk hρ,
   fun P Q hP hQ A B hHA hHB hKerA hKerB α β hα hβ hαβ hA hB =>
     lemma2_operator_ball P Q hP hQ A B hHA hHB hKerA hKerB α β hα hβ hαβ hA hB,
   by
     intro d m hm C hC hCTB ι _ _ hcard B hBH hBtr hBgram
     exact ⟨partialTraceB_posSemidef hC, theoremD_reduction_ball hm C hC hCTB hcard B hBH hBtr hBgram⟩,
   fun Φ₁ Φ₂ hΦ₁ hΦ₂ => corollary_qubit_wire_ppt2 Φ₁ Φ₂ hΦ₁ hΦ₂⟩

/-- Theorems A, B, and E: one-sided spin-factor × arbitrary PPT entanglement breaking,
open-neighborhood `(c, s)` criterion, one-sided `A^+` neighborhood × arbitrary PPT
partner, and pure-`sp(2)` dual `A'`. -/
theorem christandl_theoremsA_B_and_E :
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ →
      (∃ T : GL (Fin 4) ℂ,
        (∀ X : Mat d₁, ∃ S ∈ spinFactor, Φ₁ X = (T : Mat 4) * S * (T : Mat 4)ᴴ) ∨
        (∀ Y : Mat d₂, (T : Mat 4)ᴴ * adjointMap Φ₂ Y * (T : Mat 4) ∈ spinFactor)) →
      IsEntanglementBreaking (Φ₂.comp Φ₁)) ∧
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ → ∀ (T : GL (Fin 4) ℂ) (c s : ℝ), 0 < c → 0 < s →
      ∀ (hF0 : (F0 Φ₁ T).PosSemidef) (hG0 : (G0 Φ₂ T).PosSemidef),
      LoewnerLE ((c ^ 2) • (∑ k : Fin 5, Fk Φ₁ T k * psdPinv (F0 Φ₁ T) hF0 * Fk Φ₁ T k) +
                 (s ^ 2) • (∑ a : Fin 10, Ea Φ₁ T a * psdPinv (F0 Φ₁ T) hF0 * Ea Φ₁ T a))
        (F0 Φ₁ T) →
      LoewnerLE ((c⁻¹ ^ 2) • (∑ k : Fin 5, Gk Φ₂ T k * psdPinv (G0 Φ₂ T) hG0 * Gk Φ₂ T k) +
                 (s⁻¹ ^ 2) • (∑ a : Fin 10, Ha Φ₂ T a * psdPinv (G0 Φ₂ T) hG0 * Ha Φ₂ T a))
        (G0 Φ₂ T) →
      IsEntanglementBreaking (Φ₂.comp Φ₁)) ∧
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ → ∀ (T : GL (Fin 4) ℂ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (hF0 : (F0 Φ₁ T).PosSemidef),
      LoewnerLE ((1 - 2 * θ / 3)⁻¹ • (∑ k : Fin 5, Fk Φ₁ T k * psdPinv (F0 Φ₁ T) hF0 * Fk Φ₁ T k) +
                 (3 / θ) • (∑ a : Fin 10, Ea Φ₁ T a * psdPinv (F0 Φ₁ T) hF0 * Ea Φ₁ T a))
        (F0 Φ₁ T) →
      IsEntanglementBreaking (Φ₂.comp Φ₁)) ∧
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ → ∀ (T : GL (Fin 4) ℂ),
      (∀ k : Fin 5, Fk Φ₁ T k = 0) → (∀ k : Fin 5, Gk Φ₂ T k = 0) →
      (∃ hF0 : (F0 Φ₁ T).PosSemidef,
        LoewnerLE (∑ a : Fin 10, Ea Φ₁ T a * psdPinv (F0 Φ₁ T) hF0 * Ea Φ₁ T a) (F0 Φ₁ T)) ∧
      (∃ hG0 : (G0 Φ₂ T).PosSemidef,
        LoewnerLE (∑ a : Fin 10, Ha Φ₂ T a * psdPinv (G0 Φ₂ T) hG0 * Ha Φ₂ T a) (G0 Φ₂ T)) ∧
      IsEntanglementBreaking (Φ₂.comp Φ₁)) :=
  ⟨fun Φ₁ Φ₂ hΦ₁ hΦ₂ h => theoremA_one_sided_spin_factor Φ₁ Φ₂ hΦ₁ hΦ₂ h,
   fun Φ₁ Φ₂ hΦ₁ hΦ₂ T c s hc hs _ _ h1 h2 => theoremB_cs Φ₁ Φ₂ hΦ₁ hΦ₂ T c s hc hs h1 h2,
   fun Φ₁ Φ₂ hΦ₁ hΦ₂ T θ hθ0 hθ1 _ hAplus => theoremE_part1_Aplus_left Φ₁ Φ₂ hΦ₁ hΦ₂ T θ hθ0 hθ1 hAplus,
   fun Φ₁ Φ₂ hΦ₁ hΦ₂ T hF0k hG0k =>
     let ⟨h1, h2, h3⟩ := theoremE_part2_Aprime Φ₁ Φ₂ hΦ₁ hΦ₂ T hF0k hG0k
     ⟨⟨F0_posSemidef Φ₁ T hΦ₁.1, h1⟩, ⟨G0_posSemidef Φ₂ T hΦ₂.1, h2⟩, h3⟩⟩

/-- Theorem F(2): The squared Horodecki Hadamard private-bit channel `Φ_pbit ∘ Φ_pbit`
is entanglement breaking. -/
theorem christandl_theoremF_horodecki_pbit_sq :
    IsEntanglementBreaking (phiPbit.comp phiPbit) :=
  theoremF_part2_horodecki_pbit_sq.2.2.2

/-- Theorem G(1): Universal Breuer-Hall complete positivity and PPT preservation for
every PPT composition `M_{d₁} → M_m → M_4`. -/
theorem christandl_theoremG_breuer_hall_cp_ppt {d₁ m : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat m) (Φ₂ : Mat m →ₗ[ℂ] Mat 4)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂) :
    IsCP (breuerHallMap.comp (Φ₂.comp Φ₁)) ∧
    IsPPT (breuerHallMap.comp (Φ₂.comp Φ₁)) :=
  theoremG_part1_cp_ppt Φ₁ Φ₂ hΦ₁ hΦ₂

/-- Theorem H: Universal nonlinear `sp(2)` separability bound `S_E(C, T) ≼ 2 F₀(C, T)` on
`Sep(ℂ^d ⊗ ℂ^4)` for every `d ≥ 1` and `T ∈ GL_4(ℂ)`, together with an explicit strict-interior
`16 × 16` PPT witness `C` of trace `80034` violating `S_E ≼ 2 F₀` (hence entangled) while
escaping Breuer-Hall, CCNR (`< 1`), and CMC (`< 0`). -/
theorem christandl_theoremH_sp2_bound_and_witness :
    (∀ {d : ℕ} (C : BiMat d 4), IsSeparable C → ∀ (T : GL (Fin 4) ℂ),
      ∃ hF0 : (stateF0 C T).PosSemidef,
        LoewnerLE (∑ a : Fin 10, stateEa C T a * psdPinv (stateF0 C T) hF0 * stateEa C T a)
          ((2 : ℝ) • stateF0 C T)) ∧
    (∃ C : BiMat 4 4,
      C.PosDef ∧
      (partialTransposeB C).PosDef ∧
      C.trace = 80034 ∧
      (∀ hF0 : (stateF0 C 1).PosSemidef,
        ¬ LoewnerLE (∑ a : Fin 10, stateEa C 1 a * psdPinv (stateF0 C 1) hF0 * stateEa C 1 a)
          ((2 : ℝ) • stateF0 C 1)) ∧
      ¬ IsSeparable C ∧
      0 < Complex.re (breuerHallWitness * C).trace ∧
      0 < Complex.re (partialTransposeB breuerHallWitness * C).trace ∧
      ccnrNorm ((80034 : ℂ)⁻¹ • C) < 1 ∧
      cmcVal ((80034 : ℂ)⁻¹ • C) < 0) := by
  refine ⟨fun C hSep T =>
    ⟨partialTraceB_posSemidef ((isSeparable_posSemidef hSep).mul_mul_conjTranspose_same _),
      theoremH_part1_separable_bound C hSep T⟩, ?_⟩
  obtain ⟨hpd, htb, htr, hviol, hns, hbh1, hbh2, hccnr, hcmc⟩ := theoremH_part2_witness
  exact ⟨cIntBiMat, hpd, htb, htr, fun _ => hviol, hns, hbh1, hbh2, hccnr, hcmc⟩

#print axioms christandl_lemmas_and_reduction_ball
#print axioms christandl_theoremsA_B_and_E
#print axioms christandl_theoremF_horodecki_pbit_sq
#print axioms christandl_theoremG_breuer_hall_cp_ppt
#print axioms christandl_theoremH_sp2_bound_and_witness
