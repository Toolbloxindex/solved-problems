module

public import HerrRehn.IncidenceCriterion

@[expose] public section

namespace HerrRehn

open scoped BigOperators Matrix

section ShortestProjection

variable {n : ℕ}

/-- Double orthogonal complement inside `1^⊥_ℚ` returns the original subspace. -/
theorem orthComplementInSumZeroQ_involutive (hn : 0 < n) {VQ : Submodule ℚ (Fin n → ℚ)}
    (hVQ : VQ ≤ sumZeroSubspaceQ n) :
    orthComplementInSumZeroQ (orthComplementInSumZeroQ VQ) = VQ := by
  set WQ := orthComplementInSumZeroQ VQ
  apply le_antisymm
  · intro x hx
    have hx_sz : x ∈ sumZeroSubspaceQ n := hx.1
    have hPsum : (sumZeroProjMatQ n).mulVec x = x := sumZeroProjMatQ_mulVec_eq_self hx_sz
    have hPW : (ratProjMat WQ).mulVec x = 0 :=
      ratProjMat_mulVec_eq_zero_of_orth WQ fun w hw => by rw [dotQ_comm]; exact hx.2 w hw
    have hadd := congrArg (fun M => M.mulVec x) (ratProjMat_add_orthComplement hn hVQ)
    rw [Matrix.add_mulVec, hPsum, hPW, add_zero] at hadd
    rw [← hadd]
    exact ratProjMat_mulVec_mem VQ x
  · intro v hv
    exact ⟨hVQ hv, fun w hw => by rw [dotQ_comm]; exact hw.2 v hv⟩

/-- **Rehn's orthogonality lemma** (`RESULT-5.md`, Section 3.1; Rehn 2013, §5.4 eq. (5.31)):
For `n ≥ 2` and an orthogonal rational splitting `1^⊥ = V ⊕ W`, there cannot exist
`a, b ∈ L` (layer one) with `P_V a = 0` and `P_W b = 0`, because then `⟨a, b⟩ = 1 / n ∉ ℤ`. -/
theorem rehn_orthogonality_lemma (hn : 2 ≤ n) {VQ : Submodule ℚ (Fin n → ℚ)}
    (hVQ : VQ ≤ sumZeroSubspaceQ n) {a b : Fin n → ℤ}
    (ha : a ∈ layerOne n) (hb : b ∈ layerOne n)
    (hPa : (realProjMat VQ).mulVec (intCastVec a) = 0)
    (hPb : (realProjMat (orthComplementInSumZeroQ VQ)).mulVec (intCastVec b) = 0) : False := by
  set WQ := orthComplementInSumZeroQ VQ
  have hpos : 0 < n := by omega
  have ha_sum : ∑ i : Fin n, intCastVec a i = 1 := by
    change ∑ i : Fin n, (a i : ℝ) = 1
    exact_mod_cast ha
  have hb_sum : ∑ i : Fin n, intCastVec b i = 1 := by
    change ∑ i : Fin n, (b i : ℝ) = 1
    exact_mod_cast hb
  have ha_dec := real_decomp_sumZero hpos hVQ (intCastVec a)
  have hb_dec := real_decomp_sumZero hpos hVQ (intCastVec b)
  rw [ha_sum, hPa, add_zero] at ha_dec
  rw [hb_sum, hPb, add_zero] at hb_dec
  have hW_sum0 : ∑ i : Fin n, ((realProjMat WQ).mulVec (intCastVec a)) i = 0 := by
    have hmem : (realProjMat WQ).mulVec (intCastVec a) ∈
        Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) :=
      realProjMat_mulVec_mem WQ (intCastVec a)
    have hW_le : Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) ≤ sumZeroSubspace n := by
      rw [Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      change ∑ i : Fin n, (w i : ℝ) = 0
      have hws : ∑ i : Fin n, w i = 0 := hw.1
      exact_mod_cast hws
    exact hW_le hmem
  have hV_sum0 : ∑ i : Fin n, ((realProjMat VQ).mulVec (intCastVec b)) i = 0 := by
    have hmem : (realProjMat VQ).mulVec (intCastVec b) ∈
        Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) :=
      realProjMat_mulVec_mem VQ (intCastVec b)
    have hV_le : Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) ≤ sumZeroSubspace n := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      change ∑ i : Fin n, (v i : ℝ) = 0
      have hvs : ∑ i : Fin n, v i = 0 := hVQ hv
      exact_mod_cast hvs
    exact hV_le hmem
  have hdot_WV : dot ((realProjMat WQ).mulVec (intCastVec a))
      ((realProjMat VQ).mulVec (intCastVec b)) = 0 := by
    rw [dot_mulVec_symm (realProjMat_transpose WQ), Matrix.mulVec_mulVec,
      orthComplement_mul_realProjMat, Matrix.zero_mulVec]
    simp [dot]
  have hdot_ones : dot (((1 : ℝ) / (n : ℝ)) • onesReal n) (((1 : ℝ) / (n : ℝ)) • onesReal n) =
      1 / (n : ℝ) := by
    rw [dot_smul_left, dot_smul_right, dot_onesReal]
    have hsum1 : ∑ i : Fin n, onesReal n i = (n : ℝ) := by simp [onesReal]
    rw [hsum1]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hdot_val : dot (intCastVec a) (intCastVec b) = 1 / (n : ℝ) := by
    conv_lhs => rw [ha_dec, hb_dec]
    rw [dot_add_left, dot_add_right, dot_add_right, hdot_ones, hdot_WV, add_zero]
    have h1 : dot (((1 : ℝ) / (n : ℝ)) • onesReal n) ((realProjMat VQ).mulVec (intCastVec b)) = 0 := by
      rw [dot_smul_left, dot_comm, dot_onesReal, hV_sum0, mul_zero]
    have h2 : dot ((realProjMat WQ).mulVec (intCastVec a)) (((1 : ℝ) / (n : ℝ)) • onesReal n) = 0 := by
      rw [dot_smul_right, dot_onesReal, hW_sum0, mul_zero]
    rw [h1, h2, add_zero, add_zero]
  have hdot_int : dot (intCastVec a) (intCastVec b) = ((∑ i : Fin n, a i * b i : ℤ) : ℝ) := by
    simp [dot, intCastVec]
  let k : ℤ := ∑ i : Fin n, a i * b i
  have hk : (k : ℝ) = 1 / (n : ℝ) := hdot_int.symm.trans hdot_val
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    rw [hk]
    exact div_pos zero_lt_one (by linarith)
  have hk_lt1 : (k : ℝ) < 1 := by
    rw [hk]
    rw [div_lt_one (by linarith : (0 : ℝ) < (n : ℝ))]
    linarith
  have hk_int_pos : 0 < k := by exact_mod_cast hk_pos
  have hk_int_lt1 : k < 1 := by exact_mod_cast hk_lt1
  omega

/-- Subgroup of `G` stabilizing a vector `p : Fin n → ℝ`. -/
def vecStabilizer (G : Subgroup (Equiv.Perm (Fin n))) (p : Fin n → ℝ) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | g ∈ G ∧ permAct g p = p}
  mul_mem' {a b} ha hb := ⟨G.mul_mem ha.1 hb.1, by rw [permAct_mul, hb.2, ha.2]⟩
  one_mem' := ⟨G.one_mem, permAct_one p⟩
  inv_mem' {a} ha := ⟨G.inv_mem ha.1, by
    calc
      permAct a⁻¹ p = permAct a⁻¹ (permAct a p) := by rw [ha.2]
      _ = permAct (a⁻¹ * a) p := (permAct_mul a⁻¹ a p).symm
      _ = p := by rw [inv_mul_cancel, permAct_one]⟩

/-- The stabilizer of any nonzero vector in `1^⊥` is intransitive. -/
theorem stabilizer_not_transitive {G : Subgroup (Equiv.Perm (Fin n))} {p : Fin n → ℝ}
    (hp0 : p ∈ sumZeroSubspace n) (hpne : p ≠ 0) :
    ¬ IsTransitive (vecStabilizer G p) := by
  intro htrans
  exact hpne (eq_zero_of_fixed_of_mem_sumZero htrans hp0 fun h hh => hh.2)

/-- Existence of a shortest nonzero projected point `p ∈ P_V L` (possibly after swapping `V, W`). -/
theorem exists_shortest_nonzero_proj
    {G : Subgroup (Equiv.Perm (Fin n))}
    {VQ : Submodule ℚ (Fin n → ℚ)}
    (hle : Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) ≤ sumZeroSubspace n)
    (hne_bot : Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) ≠ ⊥)
    (hne_top : Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))) ≠ sumZeroSubspace n)
    (hinv : IsInvariantSubspace G (Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ))))) :
    ∃ VQ' : Submodule ℚ (Fin n → ℚ),
      let V' := Submodule.span ℝ (ratCastVec '' (VQ' : Set (Fin n → ℚ)))
      let WQ' := orthComplementInSumZeroQ VQ'
      let W' := Submodule.span ℝ (ratCastVec '' (WQ' : Set (Fin n → ℚ)))
      2 ≤ n ∧
      V' ≤ sumZeroSubspace n ∧ V' ≠ ⊥ ∧ V' ≠ sumZeroSubspace n ∧ IsInvariantSubspace G V' ∧
      W' ≤ sumZeroSubspace n ∧ W' ≠ ⊥ ∧ W' ≠ sumZeroSubspace n ∧ IsInvariantSubspace G W' ∧
      ∃ p : Fin n → ℝ,
        (∃ x ∈ layerOne n, (realProjMat VQ').mulVec (intCastVec x) = p) ∧
        p ≠ 0 ∧
        ∀ x ∈ layerOne n, normSq p ≤ normSq ((realProjMat VQ').mulVec (intCastVec x)) := by
  obtain ⟨h2, hW_le, hW_ne_bot, hW_ne_top, hW_inv⟩ :=
    orthComplement_properties hle hne_bot hne_top hinv
  have hpos : 0 < n := by omega
  have hVQ : VQ ≤ sumZeroSubspaceQ n := VQ_le_sumZeroQ_of_span_le hle
  set WQ := orthComplementInSumZeroQ VQ
  have hL_ne : (layerOne n).Nonempty := ⟨stdBasisInt ⟨0, hpos⟩, stdBasisInt_mem_layerOne _⟩
  by_cases hzeroV : ∃ a ∈ layerOne n, (realProjMat VQ).mulVec (intCastVec a) = 0
  · -- Swap V and W: by Rehn's lemma, 0 ∉ P_W(L).
    rcases hzeroV with ⟨a, haL, hPa⟩
    have hno0W : ∀ b ∈ layerOne n, (realProjMat WQ).mulVec (intCastVec b) ≠ 0 :=
      fun b hbL hPb => rehn_orthogonality_lemma h2 hVQ haL hbL hPa hPb
    obtain ⟨c, hc, hscaled⟩ := exists_int_mul_realProjMat_mulVec WQ
    let S : Set (Fin n → ℝ) := (realProjMat WQ).mulVec '' (intCastVec '' layerOne n)
    have hSne : S.Nonempty := by
      rcases hL_ne with ⟨x₀, hx₀⟩
      exact ⟨_, ⟨intCastVec x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩⟩
    obtain ⟨p, hpS, hpmin⟩ := exists_min_normSq_scaled_int hc hSne (by
      rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      exact hscaled x)
    rcases hpS with ⟨_, ⟨x, hxL, rfl⟩, rfl⟩
    have hinvW_orth : orthComplementInSumZeroQ WQ = VQ :=
      orthComplementInSumZeroQ_involutive hpos hVQ
    refine ⟨WQ, h2, hW_le, hW_ne_bot, hW_ne_top, hW_inv, ?_, ?_, ?_, ?_,
      (realProjMat WQ).mulVec (intCastVec x), ⟨x, hxL, rfl⟩, hno0W x hxL, ?_⟩
    · simpa [hinvW_orth] using hle
    · simpa [hinvW_orth] using hne_bot
    · simpa [hinvW_orth] using hne_top
    · simpa [hinvW_orth] using hinv
    · intro y hyL
      exact hpmin _ ⟨intCastVec y, ⟨y, hyL, rfl⟩, rfl⟩
  · -- Keep V: 0 ∉ P_V(L).
    push Not at hzeroV
    obtain ⟨c, hc, hscaled⟩ := exists_int_mul_realProjMat_mulVec VQ
    let S : Set (Fin n → ℝ) := (realProjMat VQ).mulVec '' (intCastVec '' layerOne n)
    have hSne : S.Nonempty := by
      rcases hL_ne with ⟨x₀, hx₀⟩
      exact ⟨_, ⟨intCastVec x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩⟩
    obtain ⟨p, hpS, hpmin⟩ := exists_min_normSq_scaled_int hc hSne (by
      rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      exact hscaled x)
    rcases hpS with ⟨_, ⟨x, hxL, rfl⟩, rfl⟩
    refine ⟨VQ, h2, hle, hne_bot, hne_top, hinv, hW_le, hW_ne_bot, hW_ne_top, hW_inv,
      (realProjMat VQ).mulVec (intCastVec x), ⟨x, hxL, rfl⟩, hzeroV x hxL, ?_⟩
    intro y hyL
    exact hpmin _ ⟨intCastVec y, ⟨y, hyL, rfl⟩, rfl⟩

end ShortestProjection

section Theorem2Cases

variable {n : ℕ}

/-- **Theorem 2, Case 1** (`RESULT-5.md`, Section 3.2):
If the stabilizer `H = Stab_G(p)` of a shortest nonzero projected point `p ∈ P_V L` fixes a
nonzero vector in `W = V^⊥ ∩ 1^⊥`, then translating a minimum-norm fiber lift `z ∈ F_p` by
nonnegative integer multiples of a nonzero integral `w ∈ W^H` gives an integral ray of `G`-core
points in layer one. -/
theorem theorem2_case1_fixed_direction
    {G : Subgroup (Equiv.Perm (Fin n))}
    {VQ : Submodule ℚ (Fin n → ℚ)}
    (hV_inv : IsInvariantSubspace G (Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ)))))
    (hW_le : Submodule.span ℝ (ratCastVec '' ((orthComplementInSumZeroQ VQ : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℚ))) ≤ sumZeroSubspace n)
    (hW_inv : IsInvariantSubspace G (Submodule.span ℝ (ratCastVec '' ((orthComplementInSumZeroQ VQ : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℚ)))))
    {p : Fin n → ℝ}
    (hp_mem : ∃ x ∈ layerOne n, (realProjMat VQ).mulVec (intCastVec x) = p)
    (hp_min : ∀ x ∈ layerOne n, normSq p ≤ normSq ((realProjMat VQ).mulVec (intCastVec x)))
    (hfixed : ∃ v ∈ Submodule.span ℝ (ratCastVec '' ((orthComplementInSumZeroQ VQ : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℚ))),
      v ≠ 0 ∧ ∀ h ∈ vecStabilizer G p, permAct h v = v) :
    ∃ z w : Fin n → ℤ,
      z ∈ layerOne n ∧ (∑ i : Fin n, w i = 0) ∧ w ≠ 0 ∧
      ∀ m : ℕ, IsCorePoint G (z + m • w) := by
  classical
  set WQ := orthComplementInSumZeroQ VQ
  set W := Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))
  set H := vecStabilizer G p
  have hH_le : H ≤ G := fun _ hh => hh.1
  have hW_Hinv : IsInvariantSubspace H W := fun h hh => hW_inv h (hH_le hh)
  -- Step 1: Extract a nonzero integral w ∈ W^H.
  obtain ⟨w, hw_ne, hwW, hw_fix⟩ := exists_nonzero_int_fixed_in_rational WQ hW_Hinv hfixed
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    have hR : ∑ i : Fin n, (w i : ℝ) = 0 := hW_le hwW
    exact_mod_cast hR
  have hPV_w : (realProjMat VQ).mulVec (intCastVec w) = 0 := by
    have hPW : (realProjMat WQ).mulVec (intCastVec w) = intCastVec w :=
      realProjMat_mulVec_eq_self_of_mem WQ hwW
    rw [← hPW, Matrix.mulVec_mulVec, realProjMat_mul_orthComplement, Matrix.zero_mulVec]
  -- Step 2: Pick a minimum-norm lift z in the nonempty fiber F_p.
  let F : Set (Fin n → ℤ) := {x | x ∈ layerOne n ∧ (realProjMat VQ).mulVec (intCastVec x) = p}
  have hFne : F.Nonempty := by
    rcases hp_mem with ⟨x₀, hx₀L, hx₀p⟩
    exact ⟨x₀, hx₀L, hx₀p⟩
  obtain ⟨z, ⟨hzL, hzP⟩, hzmin⟩ := exists_min_normSq_int hFne
  -- Step 3: Prove z is H-core by strict convexity of normSq on F_p.
  have hz_Hcore : IsCorePoint H z := by
    intro y hy
    rcases (mem_convexHull_orbitReal_iff H z (intCastVec y)).mp hy with ⟨c, hc0, hc1, hyc⟩
    have hyL : y ∈ layerOne n := mem_layerOne_of_mem_convexHull hzL hy
    have hyP : (realProjMat VQ).mulVec (intCastVec y) = p := by
      rw [hyc, Matrix.mulVec_sum]
      have hterm : ∀ h : H, (realProjMat VQ).mulVec (c h • permAct h.1 (intCastVec z)) = c h • p := by
        intro h
        rw [Matrix.mulVec_smul, realProjMat_comm_permAct VQ hV_inv (hH_le h.2), hzP, h.2.2]
      simp_rw [hterm, ← Finset.sum_smul, hc1, one_smul]
    have hle : normSq (intCastVec z) ≤ normSq (intCastVec y) := hzmin y ⟨hyL, hyP⟩
    have hnorm : ∀ h : H, normSq (permAct h.1 (intCastVec z)) = normSq (intCastVec z) :=
      fun h => normSq_permAct h.1 (intCastVec z)
    have hstrict := strict_convexity_normSq c (fun h : H => permAct h.1 (intCastVec z))
      (normSq (intCastVec z)) hc0 hc1 hnorm (by rw [← hyc]; exact hle)
    have hex_pos : ∃ h₀ : H, 0 < c h₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∀ h : H, c h = 0 := fun h => le_antisymm (hall h) (hc0 h)
      have : ∑ h : H, c h = 0 := by simp [h0]
      linarith
    rcases hex_pos with ⟨h₀, hh₀⟩
    have heqR : permAct h₀.1 (intCastVec z) = intCastVec y := by
      rw [hstrict h₀ hh₀, ← hyc]
    exact ⟨h₀.1, h₀.2, intCastVec_injective heqR⟩
  -- Step 4: For every m : ℕ, u = z + m • w is H-core and hence G-core by projection minimality.
  refine ⟨z, w, hzL, hw_sum, hw_ne, fun m => ?_⟩
  let u : Fin n → ℤ := z + m • w
  have huL : u ∈ layerOne n := by
    change ∑ i : Fin n, (z i + (m : ℤ) * w i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_zero, add_zero]
    exact hzL
  have huP : (realProjMat VQ).mulVec (intCastVec u) = p := by
    rw [show u = z + m • w from rfl, intCastVec_add, intCastVec_smul_nat, Matrix.mulVec_add,
      Matrix.mulVec_smul, hzP, hPV_w, smul_zero, add_zero]
  have hu_Hcore : IsCorePoint H u :=
    isCorePoint_translate_fixed (fun h hh => by rw [permAct_smul, hw_fix h hh]) hz_Hcore
  intro y hy
  rcases (mem_convexHull_orbitReal_iff G u (intCastVec y)).mp hy with ⟨c, hc0, hc1, hyc⟩
  have hyL : y ∈ layerOne n := mem_layerOne_of_mem_convexHull huL hy
  have hPy_eq : (realProjMat VQ).mulVec (intCastVec y) = ∑ g : G, c g • permAct g.1 p := by
    rw [hyc, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mulVec_smul, realProjMat_comm_permAct VQ hV_inv g.2, huP]
  have hmin_y : normSq p ≤ normSq (∑ g : G, c g • permAct g.1 p) := by
    rw [← hPy_eq]
    exact hp_min y hyL
  have hstrict := strict_convexity_normSq c (fun g : G => permAct g.1 p) (normSq p)
    hc0 hc1 (fun g => normSq_permAct g.1 p) hmin_y
  have hex_pos : ∃ g₀ : G, 0 < c g₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∀ g : G, c g = 0 := fun g => le_antisymm (hall g) (hc0 g)
    have : ∑ g : G, c g = 0 := by simp [h0]
    linarith
  rcases hex_pos with ⟨g₀, hg₀⟩
  -- Every g with c g > 0 lies in the coset g₀ H.
  have hcoset : ∀ g : G, 0 < c g → g₀.1⁻¹ * g.1 ∈ H := by
    intro g hcg
    refine ⟨G.mul_mem (G.inv_mem g₀.2) g.2, ?_⟩
    have hgp : permAct g.1 p = permAct g₀.1 p := by
      rw [hstrict g hcg, hstrict g₀ hg₀]
    rw [permAct_mul, hgp, ← permAct_mul, inv_mul_cancel, permAct_one]
  -- Pull back y by g₀⁻¹ into conv(H · u).
  let y' : Fin n → ℤ := permAct g₀.1⁻¹ y
  let cH : H → ℝ := fun h => c ⟨g₀.1 * h.1, G.mul_mem g₀.2 (hH_le h.2)⟩
  have hcH0 : ∀ h : H, 0 ≤ cH h := fun h => hc0 _
  let emb : H → G := fun h => ⟨g₀.1 * h.1, G.mul_mem g₀.2 (hH_le h.2)⟩
  have hemb_inj : Function.Injective emb := by
    intro h₁ h₂ heq
    apply Subtype.ext
    have h1 : g₀.1 * h₁.1 = g₀.1 * h₂.1 := congrArg Subtype.val heq
    exact mul_left_cancel h1
  have hsum_coset : ∀ {α : Type} [AddCommMonoid α] (f : G → α),
      (∀ g : G, c g = 0 → f g = 0) →
      ∑ h : H, f (emb h) = ∑ g : G, f g := by
    intro α _ f hf0
    have him : ∑ h : H, f (emb h) = ∑ g ∈ Finset.univ.image emb, f g := by
      rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    rw [him]
    refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg_not => ?_
    apply hf0 g
    by_contra hne
    have hpos : 0 < c g := lt_of_le_of_ne (hc0 g) (Ne.symm hne)
    have hhmem : g₀.1⁻¹ * g.1 ∈ H := hcoset g hpos
    apply hg_not
    rw [Finset.mem_image]
    refine ⟨⟨g₀.1⁻¹ * g.1, hhmem⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    change g₀.1 * (g₀.1⁻¹ * g.1) = g.1
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hcH1 : ∑ h : H, cH h = 1 := by
    calc
      ∑ h : H, cH h = ∑ g : G, c g := hsum_coset c (fun _ h => h)
      _ = 1 := hc1
  have hy'_mem : intCastVec y' ∈ convexHull ℝ (orbitReal H u) := by
    rw [mem_convexHull_orbitReal_iff]
    refine ⟨cH, hcH0, hcH1, ?_⟩
    have hy'eq : intCastVec y' = ∑ g : G, c g • permAct (g₀.1⁻¹ * g.1) (intCastVec u) := by
      change permAct g₀.1⁻¹ (intCastVec y) = _
      rw [hyc, permAct_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [permAct_smul, ← permAct_mul]
    rw [hy'eq]
    symm
    calc
      ∑ h : H, cH h • permAct h.1 (intCastVec u)
          = ∑ h : H, c (emb h) • permAct (g₀.1⁻¹ * (emb h).1) (intCastVec u) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            have hmul : g₀.1⁻¹ * (emb h).1 = h.1 := by
              change g₀.1⁻¹ * (g₀.1 * h.1) = h.1
              rw [← mul_assoc, inv_mul_cancel, one_mul]
            rw [hmul]
      _ = ∑ g : G, c g • permAct (g₀.1⁻¹ * g.1) (intCastVec u) :=
            hsum_coset (fun g => c g • permAct (g₀.1⁻¹ * g.1) (intCastVec u))
              (fun g h0 => by rw [h0, zero_smul])
  rcases hu_Hcore y' hy'_mem with ⟨h, hh, hhu⟩
  refine ⟨g₀.1 * h, G.mul_mem g₀.2 (hH_le hh), ?_⟩
  calc
    permAct (g₀.1 * h) u = permAct g₀.1 (permAct h u) := permAct_mul g₀.1 h u
    _ = permAct g₀.1 y' := by rw [hhu]
    _ = permAct (g₀.1 * g₀.1⁻¹) y := (permAct_mul g₀.1 g₀.1⁻¹ y).symm
    _ = y := by rw [mul_inv_cancel, permAct_one]

/-- **Theorem 2, Case 2** (`RESULT-5.md`, Section 3.3 — the binary incidence breakthrough!):
If `G` is primitive, `H = Stab_G(p)` is intransitive, and `W^H = 0`, then choosing any
`H`-orbit `S` produces a `G`-orbit binary incidence matrix `B` orthogonal to `W` with pairwise
distinct columns, yielding the explicit layer-one core-point ray `e_a + m (c P_W e_a)`. -/
theorem theorem2_case2_zero_fixed_space
    (hn : 0 < n)
    {G : Subgroup (Equiv.Perm (Fin n))} (hprim : IsPrimitive G)
    {WQ : Submodule ℚ (Fin n → ℚ)}
    (hW_le : Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) ≤ sumZeroSubspace n)
    (hW_ne : Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) ≠ ⊥)
    (hW_inv : IsInvariantSubspace G (Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))))
    {H : Subgroup (Equiv.Perm (Fin n))} (hH_le : H ≤ G)
    (hH_not_trans : ¬ IsTransitive H)
    (hzero_fixed : ∀ v ∈ Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))),
      (∀ h ∈ H, permAct h v = v) → v = 0) :
    ∃ z w : Fin n → ℤ,
      z ∈ layerOne n ∧ (∑ i : Fin n, w i = 0) ∧ w ≠ 0 ∧
      ∀ m : ℕ, IsCorePoint G (z + m • w) := by
  classical
  set W := Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))
  let a₀ : Fin n := ⟨0, hn⟩
  -- Step 1: Choose an H-orbit S; since H is intransitive, S is nonempty and proper.
  let S : Finset (Fin n) := Finset.univ.filter fun x => ∃ h ∈ H, h a₀ = x
  have ha₀_mem : a₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, H.one_mem, rfl⟩
  have hex_not_mem : ∃ b₀ : Fin n, b₀ ∉ S := by
    by_contra hall
    push Not at hall
    apply hH_not_trans
    intro x y
    have hx : ∃ h ∈ H, h a₀ = x := (Finset.mem_filter.mp (hall x)).2
    have hy : ∃ h ∈ H, h a₀ = y := (Finset.mem_filter.mp (hall y)).2
    rcases hx with ⟨hx', hhx', hxa⟩
    rcases hy with ⟨hy', hhy', hya⟩
    refine ⟨hy' * hx'⁻¹, H.mul_mem hhy' (H.inv_mem hhx'), ?_⟩
    simp [Equiv.Perm.mul_apply, ← hxa, hya]
  rcases hex_not_mem with ⟨b₀, hb₀_not_mem⟩
  -- Step 2: The indicator 1_S is H-invariant, so P_W(1_S) ∈ W^H = {0}.
  let indS : Fin n → ℝ := fun x => if x ∈ S then 1 else 0
  have hindS_fix : ∀ h ∈ H, permAct h indS = indS := by
    intro h hh
    ext x
    simp only [permAct, indS]
    have hiff : h⁻¹ x ∈ S ↔ x ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, hka⟩
        refine ⟨h * k, H.mul_mem hh hk, ?_⟩
        simp [Equiv.Perm.mul_apply, hka]
      · rintro ⟨k, hk, hka⟩
        refine ⟨h⁻¹ * k, H.mul_mem (H.inv_mem hh) hk, ?_⟩
        simp [Equiv.Perm.mul_apply, hka]
    by_cases hx : x ∈ S
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (fun hc => hx (hiff.mp hc)), ite_eq_right hx]
  have hPW_indS : (realProjMat WQ).mulVec indS = 0 := by
    apply hzero_fixed _ (realProjMat_mulVec_mem WQ indS)
    intro h hh
    rw [← realProjMat_comm_permAct WQ hW_inv (hH_le hh) indS, hindS_fix h hh]
  -- Step 3: Form the binary incidence matrix B with rows 1_{gS}; B P_W = 0.
  let B : Matrix G (Fin n) ℤ := Matrix.of fun g x => if g.1⁻¹ x ∈ S then 1 else 0
  have hbin : ∀ g x, B g x = 0 ∨ B g x = 1 := by
    intro g x
    simp only [B, Matrix.of_apply]
    by_cases h : g.1⁻¹ x ∈ S
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  have horth : ∀ g : G, ∀ w ∈ W, ∑ x : Fin n, (B g x : ℝ) * w x = 0 := by
    intro g w hw
    have hrow : ∀ x : Fin n, (B g x : ℝ) = permAct g.1 indS x := by
      intro x
      simp only [B, Matrix.of_apply, permAct, indS]
      by_cases h : g.1⁻¹ x ∈ S
      · rw [ite_eq_left h, ite_eq_left h]; simp
      · rw [ite_eq_right h, ite_eq_right h]; simp
    have hPW_g : (realProjMat WQ).mulVec (permAct g.1 indS) = 0 := by
      rw [realProjMat_comm_permAct WQ hW_inv g.2 indS, hPW_indS, permAct_zero]
    have hdot0 : dot (permAct g.1 indS) w = 0 :=
      (realProjMat_mulVec_eq_zero_iff WQ (permAct g.1 indS)).mp hPW_g w hw
    simp_rw [hrow]
    exact hdot0
  -- Step 4: Column equality is a G-invariant equivalence relation, not universal, hence equality
  -- by primitivity of G.
  let r : Fin n → Fin n → Prop := fun x y => ∀ g : G, B g x = B g y
  have hr_inv : IsGInvariantEquiv G r := by
    refine ⟨⟨fun x g => rfl, fun h g => (h g).symm, fun h1 h2 g => (h1 g).trans (h2 g)⟩, ?_⟩
    intro g' hg' x y hxy g
    let g₂ : G := ⟨g'⁻¹ * g.1, G.mul_mem (G.inv_mem hg') g.2⟩
    have h1 : B g (g' x) = B g₂ x := by
      simp only [B, Matrix.of_apply, g₂, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    have h2 : B g (g' y) = B g₂ y := by
      simp only [B, Matrix.of_apply, g₂, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    rw [h1, h2]
    exact hxy g₂
  have hr_not_univ : ¬ ∀ x y : Fin n, r x y := by
    intro huniv
    have hab : B ⟨1, G.one_mem⟩ a₀ = B ⟨1, G.one_mem⟩ b₀ := huniv a₀ b₀ ⟨1, G.one_mem⟩
    have ha1 : B ⟨1, G.one_mem⟩ a₀ = 1 := by
      change (if (1 : Equiv.Perm (Fin n))⁻¹ a₀ ∈ S then (1 : ℤ) else 0) = 1
      rw [inv_one, Equiv.Perm.one_apply, ite_eq_left ha₀_mem]
    have hb0 : B ⟨1, G.one_mem⟩ b₀ = 0 := by
      change (if (1 : Equiv.Perm (Fin n))⁻¹ b₀ ∈ S then (1 : ℤ) else 0) = 0
      rw [inv_one, Equiv.Perm.one_apply, ite_eq_right hb₀_not_mem]
    rw [ha1, hb0] at hab
    omega
  have hr_eq : ∀ x y : Fin n, r x y ↔ x = y :=
    (hprim.2 r hr_inv).resolve_right hr_not_univ
  have hdist : ∀ x y : Fin n, (∀ g : G, B g x = B g y) → x = y :=
    fun x y hxy => (hr_eq x y).mp hxy
  -- Step 5: Clear denominators of P_W and apply the binary incidence ray criterion!
  obtain ⟨c, hc, M, hM⟩ := exists_pos_int_mul_realProjMat WQ
  let z : Fin n → ℤ := stdBasisInt a₀
  let w : Fin n → ℤ := M.mulVec (stdBasisInt a₀)
  have hw_cast : intCastVec w = (c : ℝ) • (realProjMat WQ).mulVec (stdBasisReal a₀) := by
    ext i
    simp only [w, intCastVec, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← intCastVec_stdBasisInt]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hM i j]
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    have hmemW : (realProjMat WQ).mulVec (stdBasisReal a₀) ∈ W :=
      realProjMat_mulVec_mem WQ (stdBasisReal a₀)
    have hsumP : ∑ i : Fin n, ((realProjMat WQ).mulVec (stdBasisReal a₀)) i = 0 := hW_le hmemW
    have hR : ∑ i : Fin n, (w i : ℝ) = 0 := by
      have := congrArg (fun v : Fin n → ℝ => ∑ i : Fin n, v i) hw_cast
      simp only [intCastVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsumP, mul_zero] at this
      exact this
    exact_mod_cast hR
  have hw_ne : w ≠ 0 := by
    intro h0
    have hPa : (realProjMat WQ).mulVec (stdBasisReal a₀) ≠ 0 :=
      realProjMat_stdBasis_ne_zero_of_transitive hprim.1 WQ hW_ne hW_inv a₀
    rw [h0] at hw_cast
    have h0R : (c : ℝ) • (realProjMat WQ).mulVec (stdBasisReal a₀) = 0 := by
      rw [← hw_cast]; ext i; simp [intCastVec]
    have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc)
    exact hPa ((smul_eq_zero.mp h0R).resolve_left hcR)
  refine ⟨z, w, stdBasisInt_mem_layerOne a₀, hw_sum, hw_ne, fun m => ?_⟩
  exact (binary_incidence_core_ray hprim.1 B hbin hdist WQ hW_le hW_inv horth hM a₀ m).2.2

end Theorem2Cases

section MainTheorem2

variable {n : ℕ}

/-- **Theorem 2** (`RESULT-5.md`, Section 1 & Section 3):
Suppose `G ≤ S_n` is primitive and the real sum-zero space `1^⊥` has a nonzero proper rational
`G`-invariant subspace `V`. Then there exist integral vectors `z, w ∈ ℤ^n` with coordinate sums
`1` and `0`, respectively, and `w ≠ 0`, such that `z + m • w` is a `G`-core point for every
integer `m ≥ 0`. -/
theorem theorem2_primitive_rational_ray
    {G : Subgroup (Equiv.Perm (Fin n))} (hprim : IsPrimitive G)
    {V : Submodule ℝ (Fin n → ℝ)}
    (hV_le : V ≤ sumZeroSubspace n)
    (hV_ne_bot : V ≠ ⊥)
    (hV_ne_top : V ≠ sumZeroSubspace n)
    (hV_rat : IsRationalSubspace V)
    (hV_inv : IsInvariantSubspace G V) :
    ∃ z w : Fin n → ℤ,
      z ∈ layerOne n ∧ (∑ i : Fin n, w i = 0) ∧ w ≠ 0 ∧
      ∀ m : ℕ, IsCorePoint G (z + m • w) := by
  rcases hV_rat with ⟨VQ, rfl⟩
  obtain ⟨VQ', h2, hV'_le, _, _, hV'_inv, hW'_le, hW'_ne_bot, _, hW'_inv,
    p, hp_mem, hp_ne, hp_min⟩ :=
    exists_shortest_nonzero_proj hV_le hV_ne_bot hV_ne_top hV_inv
  set WQ' := orthComplementInSumZeroQ VQ'
  set W' := Submodule.span ℝ (ratCastVec '' (WQ' : Set (Fin n → ℚ)))
  set H := vecStabilizer G p
  by_cases hfixed : ∃ v ∈ W', v ≠ 0 ∧ ∀ h ∈ H, permAct h v = v
  · exact theorem2_case1_fixed_direction hV'_inv hW'_le hW'_inv hp_mem hp_min hfixed
  · push Not at hfixed
    have hp_sz : p ∈ sumZeroSubspace n := by
      rcases hp_mem with ⟨x, _, rfl⟩
      exact hV'_le (realProjMat_mulVec_mem VQ' (intCastVec x))
    have hH_not_trans : ¬ IsTransitive H := stabilizer_not_transitive hp_sz hp_ne
    have hzero_fixed : ∀ v ∈ W', (∀ h ∈ H, permAct h v = v) → v = 0 := by
      intro v hv hfix
      by_contra hv0
      exact hfixed v hv hv0 |> fun ⟨h, hh, hne⟩ => hne (hfix h hh)
    have hH_le : H ≤ G := fun _ hh => hh.1
    exact theorem2_case2_zero_fixed_space (by omega) hprim hW'_le hW'_ne_bot hW'_inv
      hH_le hH_not_trans hzero_fixed

/-- Infinitude of layer-one core points from an integral ray `z + m • w` (`w ≠ 0`). -/
theorem infinite_layerOne_corePoints_of_ray {G : Subgroup (Equiv.Perm (Fin n))}
    {z w : Fin n → ℤ} (hz : z ∈ layerOne n) (hw_sum : ∑ i : Fin n, w i = 0) (hw_ne : w ≠ 0)
    (hcore : ∀ m : ℕ, IsCorePoint G (z + m • w)) :
    Set.Infinite {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u} := by
  let f : ℕ → Fin n → ℤ := fun m => z + m • w
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    have hsub : ((m₁ : ℤ) - (m₂ : ℤ)) • w = 0 := by
      have h1 : (m₁ : ℤ) • w = (m₂ : ℤ) • w := by
        have := congrArg (fun v => v - z) heq
        simpa [f] using this
      rw [sub_smul, h1, sub_self]
    have hm : (m₁ : ℤ) - (m₂ : ℤ) = 0 := (smul_eq_zero.mp hsub).resolve_right hw_ne
    omega
  have hsub : Set.range f ⊆ {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u} := by
    rintro _ ⟨m, rfl⟩
    refine ⟨?_, hcore m⟩
    change ∑ i : Fin n, (z i + (m : ℤ) * w i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_zero, add_zero]
    exact hz
  exact (Set.infinite_range_of_injective hf_inj).mono hsub

end MainTheorem2

end HerrRehn
