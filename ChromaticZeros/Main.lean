module

public import ChromaticZeros.PolygonInduction
public import ChromaticZeros.Exterior
public import ChromaticZeros.Cert.All

/-!
# Main Theorems: Chromatic and Antiferromagnetic Potts Zero-Free Regions

This module assembles the certified phase-bin invariants (`ChromaticZeros.Cert.All`), the
simultaneous polygon induction (`ChromaticZeros.PolygonInduction`), and the elementary exterior
extension (`ChromaticZeros.Exterior`) to establish all main results of the paper:

- Theorem 1 (`thm_weighted_general`, `thm_weighted_triangle_free`),
- Theorem 2 (`thm_small_delta3`, `thm_small_delta4`, `thm_small_delta5`, `thm_small_delta6`),
- Corollary 1 (`cor_deg_general`, `cor_deg_triangle_free`, `cor_subcubic_six`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

/-! ## Auxiliary Helpers: Weight Scaling, Bin Coverage, and Conjugation Symmetry -/

lemma IsAFWeight.smul {V : Type*} {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsAFWeight G (fun u v => s * p u v) where
  symm u v := by rw [hp.symm u v]
  zero_of_not_adj u v h := by rw [hp.zero_of_not_adj u v h, mul_zero]
  nonneg u v := mul_nonneg hs0 (hp.nonneg u v)
  le_one u v := by nlinarith [hp.nonneg u v, hp.le_one u v]

private lemma binAngle_zero : binAngle 0 = 0 := by
  unfold binAngle; simp

private lemma exists_bin_of_checkBinCoverAux (d : Nat) (rnum rden : Int) (tri : Bool) :
    ∀ (bins : List BinSpec) (cur : Int),
      Cert.checkBinCoverAux d rnum rden tri cur bins = true →
      ∀ {θ : ℝ}, binAngle cur ≤ θ → θ ≤ Real.pi → cur < halfTurnP →
      ∃ b ∈ bins, b.d = d ∧ b.rnum = rnum ∧ b.rden = rden ∧ b.triangle = tri ∧
        binAngle b.left ≤ θ ∧ θ ≤ binAngle b.right
  | [], cur, hcov, _, _, _, hlt => by
      simp only [Cert.checkBinCoverAux, decide_eq_true_eq, beq_iff_eq] at hcov
      omega
  | b :: rest, cur, hcov, θ, hθ1, hθ2, _ => by
      simp only [Cert.checkBinCoverAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
      rcases hcov with ⟨⟨⟨⟨⟨⟨hbd, hbrn⟩, hbrd⟩, hbtri⟩, hbl⟩, _⟩, hrest⟩
      rcases le_or_gt θ (binAngle b.right) with hle | hgt
      · exact ⟨b, List.mem_cons_self, hbd, hbrn, hbrd, hbtri, hbl ▸ hθ1, hle⟩
      · have hright_lt_pi : binAngle b.right < Real.pi := lt_of_lt_of_le hgt hθ2
        have hright_lt : b.right < halfTurnP := by
          unfold binAngle at hright_lt_pi
          rw [div_lt_iff₀ halfTurnP_pos] at hright_lt_pi
          have h1 : (b.right : ℝ) * Real.pi < (halfTurnP : ℝ) * Real.pi := by linarith
          have h2 : (b.right : ℝ) < (halfTurnP : ℝ) := lt_of_mul_lt_mul_right h1 Real.pi_pos.le
          exact_mod_cast h2
        obtain ⟨b', hb', h1, h2, h3, h4, h5, h6⟩ :=
          exists_bin_of_checkBinCoverAux d rnum rden tri rest b.right hrest (le_of_lt hgt) hθ2 hright_lt
        exact ⟨b', List.mem_cons_of_mem b hb', h1, h2, h3, h4, h5, h6⟩

lemma exists_bin_of_checkBinCover {d : Nat} {rnum rden : Int} {tri : Bool} {bins : List BinSpec}
    (hcov : Cert.checkBinCover d rnum rden tri bins = true) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    ∃ b ∈ bins, b.d = d ∧ b.rnum = rnum ∧ b.rden = rden ∧ b.triangle = tri ∧
      binAngle b.left ≤ θ ∧ θ ≤ binAngle b.right := by
  cases bins with
  | nil => simp [Cert.checkBinCover] at hcov
  | cons b rest =>
      simp only [Cert.checkBinCover, Bool.and_eq_true] at hcov
      exact exists_bin_of_checkBinCoverAux d rnum rden tri (b :: rest) 0 hcov.2
        (by rw [binAngle_zero]; exact hθ0) hθpi (by decide)

/-- Conjugation symmetry reduces any `q ≠ 0` to `q'` with `‖q'‖ = ‖q‖` and
    `‖q'‖ / q' = exp(I * θ)` for `θ ∈ [0, π]`. -/
lemma exists_upper_half_conj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} {q : ℂ} (hq : q ≠ 0) :
    ∃ q' : ℂ, q' ≠ 0 ∧ ‖q'‖ = ‖q‖ ∧
      (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧ ((‖q'‖ : ℂ) / q') = Complex.exp (Complex.I * (θ : ℂ))) ∧
      (pottsZ G p q' ≠ 0 → pottsZ G p q ≠ 0) := by
  have hpolar : (‖q‖ : ℂ) * Complex.exp ((Complex.arg q : ℂ) * Complex.I) = q :=
    Complex.norm_mul_exp_arg_mul_I q
  by_cases harg : Complex.arg q ≤ 0
  · refine ⟨q, hq, rfl, ⟨-Complex.arg q, neg_nonneg.mpr harg, by linarith [Complex.neg_pi_lt_arg q], ?_⟩, id⟩
    rw [div_eq_iff hq]
    have h0 : Complex.I * ((-Complex.arg q : ℝ) : ℂ) + (Complex.arg q : ℂ) * Complex.I = 0 := by
      push_cast; ring
    calc (‖q‖ : ℂ) = (‖q‖ : ℂ) * 1 := (mul_one _).symm
      _ = (‖q‖ : ℂ) * Complex.exp (Complex.I * ((-Complex.arg q : ℝ) : ℂ) + (Complex.arg q : ℂ) * Complex.I) := by
          rw [h0, Complex.exp_zero]
      _ = Complex.exp (Complex.I * ((-Complex.arg q : ℝ) : ℂ)) *
          ((‖q‖ : ℂ) * Complex.exp ((Complex.arg q : ℂ) * Complex.I)) := by
          rw [Complex.exp_add]; ring
      _ = Complex.exp (Complex.I * ((-Complex.arg q : ℝ) : ℂ)) * q := by rw [hpolar]
  · set q' : ℂ := starRingEnd ℂ q
    have hq'ne : q' ≠ 0 := by dsimp [q']; intro h; exact hq ((map_eq_zero (starRingEnd ℂ)).mp h)
    have hq'norm : ‖q'‖ = ‖q‖ := Complex.norm_conj q
    have hpolar' : (‖q‖ : ℂ) * Complex.exp (-((Complex.arg q : ℂ) * Complex.I)) = q' := by
      have h1 := congrArg (starRingEnd ℂ) hpolar
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I] at h1
      simpa [q', mul_neg] using h1
    refine ⟨q', hq'ne, hq'norm, ⟨Complex.arg q, (not_le.mp harg).le, Complex.arg_le_pi q, ?_⟩, ?_⟩
    · rw [div_eq_iff hq'ne, hq'norm]
      have h0 : Complex.I * (Complex.arg q : ℂ) + -((Complex.arg q : ℂ) * Complex.I) = 0 := by ring
      calc (‖q‖ : ℂ) = (‖q‖ : ℂ) * 1 := (mul_one _).symm
        _ = (‖q‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg q : ℂ) + -((Complex.arg q : ℂ) * Complex.I)) := by
            rw [h0, Complex.exp_zero]
        _ = Complex.exp (Complex.I * (Complex.arg q : ℂ)) *
            ((‖q‖ : ℂ) * Complex.exp (-((Complex.arg q : ℂ) * Complex.I))) := by
            rw [Complex.exp_add]; ring
        _ = Complex.exp (Complex.I * (Complex.arg q : ℂ)) * q' := by rw [hpolar']
    · intro hne h0
      apply hne
      dsimp [q']
      rw [pottsZ_conj, h0, map_zero]

/-! ## Theorem 1: Weighted General and Triangle-Free Bounds -/

/-- **Theorem 1(i)** (`thm:weighted`): For any finite simple graph `G` with antiferromagnetic
    Potts weights `p_e ∈ [0, 1]` and any `q ∈ ℂ \ {0}` with `|q| ≥ (367/100) * D`,
    we have `Z_G(q) ≠ 0`. -/
theorem thm_weighted_general {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {q : ℂ} (hq : q ≠ 0) (hr : (367 / 100 : ℝ) * weightedRemDeg G p ≤ ‖q‖) :
    pottsZ G p q ≠ 0 := by
  obtain ⟨q', hq'ne, hq'norm, ⟨θ, hθ0, hθpi, hz'⟩, hconj⟩ := exists_upper_half_conj (G := G) (p := p) hq
  apply hconj
  obtain ⟨b, hb_mem, hbd, hbrn, hbrd, hbtri, hθ1, hθ2⟩ :=
    exists_bin_of_checkBinCover Cert.generalBins_cover hθ0 hθpi
  have hchk := Cert.generalBins_ok b hb_mem
  have hq'_pos : 0 < ‖q'‖ := norm_pos_iff.mpr hq'ne
  set Bparam : ℝ := ‖q'‖ * (100 / 367 : ℝ)
  have hBpos : 0 < Bparam := by positivity
  have hBD : weightedRemDeg G p ≤ Bparam := by dsimp [Bparam]; linarith [hq'norm]
  have hscale : Bparam / ‖q'‖ = binXReal b := by
    unfold binXReal binXNum binXDen
    rw [hbd, hbrn, hbrd]
    simp only [beq_self_eq_true, ↓reduceIte]
    dsimp [Bparam]
    field_simp [hq'_pos.ne']
    norm_num
  exact bin_zero_free_continuous hp hchk hbd hq'ne hz' hBpos hBD hscale hθ1 hθ2
    (fun h => by rw [hbtri] at h; cases h)

/-- **Theorem 1(ii)** (`thm:weighted`): For any finite triangle-free simple graph `G` with
    antiferromagnetic Potts weights `p_e ∈ [0, 1]` and any `q ∈ ℂ \ {0}` with
    `|q| ≥ (365/100) * max(D, 6 * p_*)`, we have `Z_G(q) ≠ 0`. -/
theorem thm_weighted_triangle_free {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (htri : IsTriangleFree G) {q : ℂ} (hq : q ≠ 0)
    (hr : (365 / 100 : ℝ) * max (weightedRemDeg G p) (6 * maxEdgeWeight G p) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 := by
  obtain ⟨q', hq'ne, hq'norm, ⟨θ, hθ0, hθpi, hz'⟩, hconj⟩ := exists_upper_half_conj (G := G) (p := p) hq
  apply hconj
  obtain ⟨b, hb_mem, hbd, hbrn, hbrd, _, hθ1, hθ2⟩ :=
    exists_bin_of_checkBinCover Cert.trifreeBins_cover hθ0 hθpi
  have hchk := Cert.trifreeBins_ok b hb_mem
  have hq'_pos : 0 < ‖q'‖ := norm_pos_iff.mpr hq'ne
  set Bparam : ℝ := ‖q'‖ * (20 / 73 : ℝ)
  have hBpos : 0 < Bparam := by positivity
  have hmax_le : max (weightedRemDeg G p) (6 * maxEdgeWeight G p) ≤ Bparam := by
    dsimp [Bparam]; linarith [hq'norm]
  have hBD : weightedRemDeg G p ≤ Bparam := (le_max_left _ _).trans hmax_le
  have h6p : 6 * maxEdgeWeight G p ≤ Bparam := (le_max_right _ _).trans hmax_le
  have hscale : Bparam / ‖q'‖ = binXReal b := by
    unfold binXReal binXNum binXDen
    rw [hbd, hbrn, hbrd]
    simp only [beq_self_eq_true, ↓reduceIte]
    dsimp [Bparam]
    field_simp [hq'_pos.ne']
    norm_num
  exact bin_zero_free_continuous hp hchk hbd hq'ne hz' hBpos hBD hscale hθ1 hθ2
    (fun _ => ⟨htri, h6p⟩)

/-! ## Theorem 2: Small-Degree Exterior Bounds (`Δ ≤ 3, 4, 5, 6`) -/

private theorem small_deg_zero_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {d : ℕ} (hd2 : 2 ≤ d) (hdeg : HasMaxDegLe G (d + 1))
    {rnum rden : ℤ} (hrnum : 0 < rnum) (hrden : 0 < rden)
    {bins : List BinSpec}
    (hbins_ok : ∀ b ∈ bins, checkBin b = true)
    (hbins_cov : Cert.checkBinCover d rnum rden false bins = true) :
    ∀ q : ℂ, (rnum : ℝ) / (rden : ℝ) ≤ ‖q‖ → pottsZ G p q ≠ 0 := by
  classical
  have hρ : (0 : ℝ) < (rnum : ℝ) / (rden : ℝ) :=
    div_pos (by exact_mod_cast hrnum) (by exact_mod_cast hrden)
  refine exterior_zero_free G p ((rnum : ℝ) / (rden : ℝ)) hρ ?_
  intro s hs q hq_norm
  have hq_ne : q ≠ 0 := norm_pos_iff.mp (hq_norm.symm ▸ hρ)
  obtain ⟨q', hq'ne, hq'norm, ⟨θ, hθ0, hθpi, hz'⟩, hconj⟩ :=
    exists_upper_half_conj (G := G) (p := fun u v => s * p u v) hq_ne
  apply hconj
  obtain ⟨b, hb_mem, hbd, hbrn, hbrd, _, hθ1, hθ2⟩ :=
    exists_bin_of_checkBinCover hbins_cov hθ0 hθpi
  have hchk := hbins_ok b hb_mem
  have hdn : b.d = b.n := by
    rcases (unpack_checkBin hchk).hd_mode with h0 | ⟨hdn, _, _⟩
    · omega
    · exact hdn
  exact bin_zero_free_discrete (hp.smul hs.1 hs.2) hchk (hbd ▸ hd2) hdn (hbd ▸ hdeg)
    hq'ne hz' (by rw [hq'norm, hq_norm, hbrn, hbrd]) hθ1 hθ2

/-- **Theorem 2 (`Δ ≤ 3`)** (`thm:small`): For every subcubic graph `G` (`Δ ≤ 3`) and all
    antiferromagnetic Potts weights `p_e ∈ [0, 1]`, `Z_G(q) ≠ 0` for all `|q| ≥ 297/50 = 5.94`. -/
theorem thm_small_delta3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (hdeg : HasMaxDegLe G 3) {q : ℂ} (hr : (297 / 50 : ℝ) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 :=
  small_deg_zero_free hp (d := 2) (by decide) hdeg (rnum := 297) (rden := 50)
    (by decide) (by decide) Cert.delta3Bins_ok Cert.delta3Bins_cover q (by norm_num at hr ⊢; exact hr)

/-- **Theorem 2 (`Δ ≤ 4`)** (`thm:small`): For every graph `G` of maximum degree `≤ 4` and all
    antiferromagnetic Potts weights `p_e ∈ [0, 1]`, `Z_G(q) ≠ 0` for all `|q| ≥ 963/100 = 9.63`. -/
theorem thm_small_delta4 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (hdeg : HasMaxDegLe G 4) {q : ℂ} (hr : (963 / 100 : ℝ) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 :=
  small_deg_zero_free hp (d := 3) (by decide) hdeg (rnum := 963) (rden := 100)
    (by decide) (by decide) Cert.delta4Bins_ok Cert.delta4Bins_cover q (by norm_num at hr ⊢; exact hr)

/-- **Theorem 2 (`Δ ≤ 5`)** (`thm:small`): For every graph `G` of maximum degree `≤ 5` and all
    antiferromagnetic Potts weights `p_e ∈ [0, 1]`, `Z_G(q) ≠ 0` for all `|q| ≥ 333/25 = 13.32`. -/
theorem thm_small_delta5 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (hdeg : HasMaxDegLe G 5) {q : ℂ} (hr : (333 / 25 : ℝ) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 :=
  small_deg_zero_free hp (d := 4) (by decide) hdeg (rnum := 333) (rden := 25)
    (by decide) (by decide) Cert.delta5Bins_ok Cert.delta5Bins_cover q (by norm_num at hr ⊢; exact hr)

/-- **Theorem 2 (`Δ ≤ 6`)** (`thm:small`): For every graph `G` of maximum degree `≤ 6` and all
    antiferromagnetic Potts weights `p_e ∈ [0, 1]`, `Z_G(q) ≠ 0` for all `|q| ≥ 1699/100 = 16.99`. -/
theorem thm_small_delta6 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (hdeg : HasMaxDegLe G 6) {q : ℂ} (hr : (1699 / 100 : ℝ) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 :=
  small_deg_zero_free hp (d := 5) (by decide) hdeg (rnum := 1699) (rden := 100)
    (by decide) (by decide) Cert.delta6Bins_ok Cert.delta6Bins_cover q (by norm_num at hr ⊢; exact hr)

/-! ## Corollary 1: Unconditional Degree Bounds -/

/-- **Corollary 1 (general)** (`cor:deg`): For every `Δ ≥ 3`, every finite simple graph `G` of
    maximum degree `≤ Δ`, and every choice of real antiferromagnetic Potts edge weights
    `p_e ∈ [0, 1]`, every complex zero `q` of `Z_G(q)` satisfies `|q| < (367/100) * (Δ - 1)`. -/
theorem cor_deg_general {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : HasMaxDegLe G Δ)
    {q : ℂ} (hzero : pottsZ G p q = 0) :
    ‖q‖ < (367 / 100 : ℝ) * ((Δ : ℝ) - 1) := by
  by_contra hge
  push Not at hge
  have hΔR : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hq_pos : 0 < ‖q‖ := by linarith
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
  by_cases h3 : Δ = 3
  · subst h3
    exact thm_small_delta3 hp hdeg (by norm_num at hge ⊢; linarith) hzero
  · by_cases h4 : Δ = 4
    · subst h4
      exact thm_small_delta4 hp hdeg (by norm_num at hge ⊢; linarith) hzero
    · by_cases h5 : Δ = 5
      · subst h5
        exact thm_small_delta5 hp hdeg (by norm_num at hge ⊢; linarith) hzero
      · by_cases h6 : Δ = 6
        · subst h6
          exact thm_small_delta6 hp hdeg (by norm_num at hge ⊢; linarith) hzero
        · classical
          have hD : weightedRemDeg G p ≤ (Δ : ℝ) - 1 :=
            weightedRemDeg_le_sub_one hp (by omega) hdeg
          exact thm_weighted_general hp hq_ne (by linarith) hzero

/-- **Corollary 1 (triangle-free)** (`cor:deg`): For every `Δ ≥ 3`, every finite triangle-free
    simple graph `G` of maximum degree `≤ Δ`, and every choice of real antiferromagnetic Potts
    edge weights `p_e ∈ [0, 1]`, every complex zero `q` of `Z_G(q)` satisfies
    `|q| < (365/100) * (Δ - 1)`. -/
theorem cor_deg_triangle_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (htri : IsTriangleFree G) {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : HasMaxDegLe G Δ)
    {q : ℂ} (hzero : pottsZ G p q = 0) :
    ‖q‖ < (365 / 100 : ℝ) * ((Δ : ℝ) - 1) := by
  by_contra hge
  push Not at hge
  have hΔR : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hq_pos : 0 < ‖q‖ := by linarith
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
  by_cases h3 : Δ = 3
  · subst h3
    exact thm_small_delta3 hp hdeg (by norm_num at hge ⊢; linarith) hzero
  · by_cases h4 : Δ = 4
    · subst h4
      exact thm_small_delta4 hp hdeg (by norm_num at hge ⊢; linarith) hzero
    · by_cases h5 : Δ = 5
      · subst h5
        exact thm_small_delta5 hp hdeg (by norm_num at hge ⊢; linarith) hzero
      · by_cases h6 : Δ = 6
        · subst h6
          exact thm_small_delta6 hp hdeg (by norm_num at hge ⊢; linarith) hzero
        · classical
          have hΔ7 : 7 ≤ Δ := by omega
          have hΔ7R : (7 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ7
          have hD : weightedRemDeg G p ≤ (Δ : ℝ) - 1 :=
            weightedRemDeg_le_sub_one hp (by omega) hdeg
          have h6p : 6 * maxEdgeWeight G p ≤ (Δ : ℝ) - 1 := by
            linarith [maxEdgeWeight_le_one hp]
          have hmax : max (weightedRemDeg G p) (6 * maxEdgeWeight G p) ≤ (Δ : ℝ) - 1 :=
            max_le hD h6p
          exact thm_weighted_triangle_free hp htri hq_ne (by linarith) hzero

/-- **Corollary 1 (subcubic threshold `|q| ≥ 6`)** (`cor:deg`): For every finite subcubic
    simple graph `G` (`Δ ≤ 3`) and all antiferromagnetic Potts weights `p_e ∈ [0, 1]`,
    `Z_G(q) ≠ 0` whenever `|q| ≥ 6`. -/
theorem cor_subcubic_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (hdeg : HasMaxDegLe G 3) {q : ℂ} (hr : (6 : ℝ) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 :=
  thm_small_delta3 hp hdeg (by linarith)

end ChromaticZeros
