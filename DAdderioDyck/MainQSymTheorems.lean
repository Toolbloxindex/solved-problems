module

public import DAdderioDyck.Involution
public import DAdderioDyck.QSym

/-!
# Main Quasisymmetric Theorems: Conjectures 11.4, 11.1, and 11.3 (Proof 1)

This module proves from first principles:
1. Lemma 3.1 (`omega_R_G_S_fundamental`): the fundamental quasisymmetric expansion of
   `ω R_{G, S}[X]` for every naturally labelled co-comparability graph `G = Inc(P)`.
2. Theorem 1 (`conj_11_4_cocomp`, `conj_11_4_interval`): Conjecture 11.4 of D'Adderio,
   Riccardi, and Siconolfi (forest-level type-1 quasisymmetric power-sum expansion).
3. Corollary 2 (`conj_11_1_cocomp`, `conj_11_1_interval`): Conjecture 11.1 of D'Adderio,
   Riccardi, and Siconolfi (chromatic quasisymmetric function `Ψ_α` expansion).
4. Shareshian-Wachs Theorem 4.5 (`chiG_isSym_of_dyck`): symmetry of `χ_G[X; q]` for every
   Dyck graph `G`, proved via the elementary alternating-path color-swap involution.
5. Theorem 3 (`conj_11_3_from_sym`, `conj_11_3_dyck_proof1`, `athanasiadis_power_sum_formula`):
   Conjecture 11.3 (`N_{G, α}(q) = N_{G, λ(α)}(q)`) and Athanasiadis's power-sum formula.
6. Flip symmetry of `χ_G[X; q]` (`chiG_flip_eq_of_dyck`) and the single-block flip identity
   `N_{H^flip, (m)}(q) = N_{H, (m)}(q)` (`single_block_flip_dyck`) for Dyck graphs.
-/

@[expose] public section

namespace DAdderioDyck

noncomputable section

/-! ## Coloring Content, `R_{G, S}[X]`, and `χ_G[X; q]` -/

/-- The monomial content `x_κ` of a coloring `κ : Fin n → ℕ`, represented as a finitely supported
exponent vector `ℕ →₀ ℕ`. -/
def coloringContent {n : ℕ} (κ : Fin n → ℕ) : ℕ →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (κ i) 1

lemma coloringContent_apply {n : ℕ} (κ : Fin n → ℕ) (c : ℕ) :
    coloringContent κ c = (Finset.univ.filter (fun i : Fin n => κ i = c)).card := by
  unfold coloringContent
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]

lemma mem_support_coloringContent {n : ℕ} (κ : Fin n → ℕ) (i : Fin n) :
    κ i ∈ (coloringContent κ).support := by
  rw [Finsupp.mem_support_iff, coloringContent_apply]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n => κ j = κ i) := by simp
  exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, hmem⟩)

lemma compOfMonomial_coloringContent_sum {n : ℕ} (κ : Fin n → ℕ) :
    (compOfMonomial (coloringContent κ)).sum = n := by
  rw [compOfMonomial_sum, coloringContent, finsupp_sum_finsetSum_single]
  simp

lemma coloringContent_comp_perm {n : ℕ} (κ : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    coloringContent (κ ∘ σ) = coloringContent κ := by
  unfold coloringContent
  exact Equiv.sum_comp σ (fun i : Fin n => Finsupp.single (κ i) 1)

lemma coloringContent_mapDomain {n : ℕ} (κ : Fin n → ℕ) (π : Equiv.Perm ℕ) :
    (coloringContent κ).mapDomain π = coloringContent (π ∘ κ) := by
  unfold coloringContent
  have h := map_sum (Finsupp.mapDomain.addMonoidHom (α := ℕ) (β := ℕ) (M := ℕ) π)
    (fun i : Fin n => Finsupp.single (κ i) 1) Finset.univ
  change (∑ i : Fin n, Finsupp.single (κ i) 1).mapDomain π =
      ∑ i : Fin n, (Finsupp.single (κ i) 1).mapDomain π at h
  rw [h]
  simp [Finsupp.mapDomain_single]

/-- Lift a coloring valued in `e.support` to a coloring valued in `ℕ`. -/
def liftColor {n : ℕ} {e : ℕ →₀ ℕ} (f : Fin n → e.support) : Fin n → ℕ :=
  fun i => (f i).val

/-- The finite set of all colorings `κ : Fin n → ℕ` with content `e`, represented as functions
`Fin n → e.support`. -/
def coloringsWithContent (n : ℕ) (e : ℕ →₀ ℕ) : Finset (Fin n → e.support) :=
  Finset.univ.filter (fun f => coloringContent (liftColor f) = e)

/-- The forest-level quasisymmetric function `R_{G, S}[X]` over a commutative ring `R`:
`R_{G, S}[X] = ∑_{κ ∈ PC(G), CoInv_G(κ) = E \ S} x_κ` (Eq. (1.5)). -/
def R_G_S_over (R : Type*) [CommRing R] {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (S : Finset (Fin n × Fin n)) : MvPowerSeries ℕ R :=
  fun e => (((coloringsWithContent n e).filter (fun f =>
    ProperColoring G (liftColor f) ∧ coInvSetColor G (liftColor f) = edgeSet G \ S)).card : R)

/-- The forest-level quasisymmetric function `R_{G, S}[X]` over `ℚ`. -/
abbrev R_G_S {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (S : Finset (Fin n × Fin n)) : MvPowerSeries ℕ ℚ :=
  R_G_S_over ℚ G S

/-- The chromatic quasisymmetric function
`χ_G[X; q] = ∑_{κ ∈ PC(G)} q^{coinv_G(κ)} x_κ ∈ MvPowerSeries ℕ (Polynomial ℚ)`. -/
def chiG {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] : MvPowerSeries ℕ (Polynomial ℚ) :=
  fun e => ∑ f ∈ (coloringsWithContent n e).filter (fun f => ProperColoring G (liftColor f)),
    (Polynomial.X : Polynomial ℚ) ^ (coInvCountColor G (liftColor f))

lemma coeff_R_G_S_over (R : Type*) [CommRing R] {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (S : Finset (Fin n × Fin n)) (e : ℕ →₀ ℕ) :
    MvPowerSeries.coeff e (R_G_S_over R G S) =
      (((coloringsWithContent n e).filter (fun f =>
        ProperColoring G (liftColor f) ∧ coInvSetColor G (liftColor f) = edgeSet G \ S)).card : R) :=
  rfl

lemma coeff_chiG {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (e : ℕ →₀ ℕ) :
    MvPowerSeries.coeff e (chiG G) =
      ∑ f ∈ (coloringsWithContent n e).filter (fun f => ProperColoring G (liftColor f)),
        (Polynomial.X : Polynomial ℚ) ^ (coInvCountColor G (liftColor f)) :=
  rfl

lemma chiG_eq_sum_R_G_S {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] :
    chiG G = ∑ S ∈ (edgeSet G).powerset,
      ((Polynomial.X : Polynomial ℚ) ^ ((edgeSet G).card - S.card)) •
        R_G_S_over (Polynomial ℚ) G S := by
  refine MvPowerSeries.ext fun e => ?_
  rw [coeff_chiG, map_sum]
  simp only [LinearMap.map_smul, coeff_R_G_S_over, smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun f : Fin n → e.support => edgeSet G \ coInvSetColor G (liftColor f))
    (t := (edgeSet G).powerset)
    (fun f _ => Finset.mem_powerset.mpr Finset.sdiff_subset)]
  apply Finset.sum_congr rfl
  intro S hS
  have hSsub : S ⊆ edgeSet G := Finset.mem_powerset.mp hS
  have hfilt :
      ((coloringsWithContent n e).filter (fun f => ProperColoring G (liftColor f))).filter
        (fun f => edgeSet G \ coInvSetColor G (liftColor f) = S) =
      (coloringsWithContent n e).filter (fun f =>
        ProperColoring G (liftColor f) ∧ coInvSetColor G (liftColor f) = edgeSet G \ S) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hf, hp⟩, hsd⟩
      refine ⟨hf, hp, ?_⟩
      rw [← hsd, Finset.sdiff_sdiff_eq_self (coInvSetColor_subset_edgeSet G _)]
    · rintro ⟨hf, hp, hco⟩
      refine ⟨⟨hf, hp⟩, ?_⟩
      rw [hco, Finset.sdiff_sdiff_eq_self hSsub]
  rw [hfilt]
  have hconst : ∀ f ∈ (coloringsWithContent n e).filter (fun f =>
      ProperColoring G (liftColor f) ∧ coInvSetColor G (liftColor f) = edgeSet G \ S),
      (Polynomial.X : Polynomial ℚ) ^ (coInvCountColor G (liftColor f)) =
        (Polynomial.X : Polynomial ℚ) ^ ((edgeSet G).card - S.card) := by
    intro f hf
    have hco := (Finset.mem_filter.mp hf).2.2
    rw [coInvCountColor, hco, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ## Left-to-Right Standardization and Lemma 3.1 -/

/-- Strict lexicographic order on vertices induced by a coloring `κ`: `(κ u, u) < (κ v, v)`. -/
def lexLt {n : ℕ} (κ : Fin n → ℕ) (u v : Fin n) : Prop :=
  κ u < κ v ∨ (κ u = κ v ∧ u < v)

instance instDecidableLexLt {n : ℕ} (κ : Fin n → ℕ) (u v : Fin n) : Decidable (lexLt κ u v) := by
  unfold lexLt
  infer_instance

lemma lexLt_irrefl {n : ℕ} (κ : Fin n → ℕ) (u : Fin n) : ¬ lexLt κ u u := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma lexLt_trans {n : ℕ} (κ : Fin n → ℕ) {u v w : Fin n}
    (h1 : lexLt κ u v) (h2 : lexLt κ v w) : lexLt κ u w := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a.symm ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩

lemma lexLt_trichotomous {n : ℕ} (κ : Fin n → ℕ) {u v : Fin n} (hne : u ≠ v) :
    lexLt κ u v ∨ lexLt κ v u := by
  rcases lt_trichotomy (κ u) (κ v) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hne with huv | hvu
    · exact Or.inl (Or.inr ⟨h, huv⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hvu⟩)
  · exact Or.inr (Or.inl h)

/-- Rank of `u` under `lexLt κ`. -/
def stdPermRank {n : ℕ} (κ : Fin n → ℕ) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => lexLt κ v u)).card

lemma stdPermRank_lt {n : ℕ} (κ : Fin n → ℕ) (u : Fin n) : stdPermRank κ u < n := by
  unfold stdPermRank
  have hss : Finset.univ.filter (fun v : Fin n => lexLt κ v u) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => ?_⟩
    have hmem : u ∈ Finset.univ.filter (fun v : Fin n => lexLt κ v u) := by
      rw [heq]; exact Finset.mem_univ u
    exact lexLt_irrefl κ u (Finset.mem_filter.mp hmem).2
  simpa using Finset.card_lt_card hss

lemma stdPermRank_lt_of_lexLt {n : ℕ} (κ : Fin n → ℕ) {u v : Fin n} (h : lexLt κ u v) :
    stdPermRank κ u < stdPermRank κ v := by
  unfold stdPermRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, ?_, ?_⟩
    · simp [h]
    · simp [lexLt_irrefl κ u]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact lexLt_trans κ hw h

/-- Left-to-right standardization `φ(κ) ∈ S_n` of a coloring `κ : Fin n → ℕ`. -/
def stdPerm {n : ℕ} (κ : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun u : Fin n => ⟨stdPermRank κ u, stdPermRank_lt κ u⟩)
    (Finite.injective_iff_bijective.mp fun u v heq => by
      by_contra hne
      have hval : stdPermRank κ u = stdPermRank κ v := congrArg Fin.val heq
      rcases lexLt_trichotomous κ hne with h | h
      · exact absurd hval (ne_of_lt (stdPermRank_lt_of_lexLt κ h))
      · exact absurd hval.symm (ne_of_lt (stdPermRank_lt_of_lexLt κ h)))

lemma stdPerm_lt_iff {n : ℕ} (κ : Fin n → ℕ) (u v : Fin n) :
    stdPerm κ u < stdPerm κ v ↔ lexLt κ u v := by
  constructor
  · intro hlt
    have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
    rcases lexLt_trichotomous κ hne with h | h
    · exact h
    · exfalso
      have hgt : stdPerm κ v < stdPerm κ u := stdPermRank_lt_of_lexLt κ h
      exact lt_asymm hlt hgt
  · intro h
    exact stdPermRank_lt_of_lexLt κ h

lemma coInvSetColor_stdPerm {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {κ : Fin n → ℕ} (hκ : ProperColoring G κ) :
    coInvSetColor G (permColor (stdPerm κ)) = coInvSetColor G κ := by
  ext ⟨u, v⟩
  simp only [coInvSetColor, Finset.mem_filter, mem_edgeSet]
  simp only [permColor]
  constructor
  · rintro ⟨⟨huv, hadj⟩, hlt⟩
    refine ⟨⟨huv, hadj⟩, ?_⟩
    have hlex : lexLt κ u v := (stdPerm_lt_iff κ u v).mp hlt
    rcases hlex with h | ⟨heq, _⟩
    · exact h
    · exact absurd heq (hκ u v hadj)
  · rintro ⟨⟨huv, hadj⟩, hlt⟩
    exact ⟨⟨huv, hadj⟩, (stdPerm_lt_iff κ u v).mpr (Or.inl hlt)⟩

/-- Helper: two permutations of `Fin n` with identical strict order relations are equal. -/
lemma perm_eq_of_lt_iff {n : ℕ} (π1 π2 : Equiv.Perm (Fin n))
    (h : ∀ u v : Fin n, π1 u < π1 v ↔ π2 u < π2 v) : π1 = π2 := by
  ext u
  have hrank : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n),
      (Finset.univ.filter (fun y : Fin n => π y < π x)).card = (π x).val := by
    intro π x
    trans (Finset.range (π x).val).card
    · refine Finset.card_bij (fun y _ => (π y).val) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
      · intro a _ b _ hab; exact π.injective (Fin.ext hab)
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        refine ⟨π.symm ⟨m, lt_trans hm' (π x).isLt⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact hm'
    · exact Finset.card_range _
  rw [← hrank π1 u, ← hrank π2 u]
  congr 1; ext y; simp [h y u]

/-- P-partition characterization (Eq. (3.2) of the manuscript) for naturally labelled
co-comparability graphs `G = Inc(P)`. -/
lemma proper_and_stdPerm_iff {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) (π : Equiv.Perm (Fin n)) (κ : Fin n → ℕ) :
    (ProperColoring G κ ∧ stdPerm κ = π) ↔
      (∀ r : Fin (n - 1),
        κ (π.symm ⟨r.val, by omega⟩) ≤ κ (π.symm ⟨r.val + 1, by omega⟩) ∧
        (r ∈ desG G π.symm →
          κ (π.symm ⟨r.val, by omega⟩) < κ (π.symm ⟨r.val + 1, by omega⟩))) := by
  constructor
  · rintro ⟨hprop, rfl⟩ r
    set u := (stdPerm κ).symm ⟨r.val, by omega⟩
    set v := (stdPerm κ).symm ⟨r.val + 1, by omega⟩
    have hlt_std : stdPerm κ u < stdPerm κ v := by
      simp only [u, v, Equiv.apply_symm_apply, Fin.lt_def]; omega
    have hlex : lexLt κ u v := (stdPerm_lt_iff κ u v).mp hlt_std
    constructor
    · rcases hlex with h | ⟨heq, _⟩
      · exact le_of_lt h
      · exact le_of_eq heq
    · intro hdes
      simp only [desG, Finset.mem_filter, Finset.mem_univ, true_and] at hdes
      rcases hlex with h | ⟨heq, huv⟩
      · exact h
      · exfalso
        rcases hdes with hvu | hadj
        · exact lt_asymm huv hvu
        · exact hprop u v hadj heq
  · intro hcond
    have hmono : ∀ i j : Fin n, i ≤ j → κ (π.symm i) ≤ κ (π.symm j) := by
      intro i j hij
      suffices ∀ d : ℕ, ∀ a : ℕ, (ha : a + d < n) →
          κ (π.symm ⟨a, by omega⟩) ≤ κ (π.symm ⟨a + d, ha⟩) by
        have h1 := this (j.val - i.val) i.val (by omega)
        have heq1 : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
        have heq2 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp only; omega)
        rw [heq1, heq2] at h1
        exact h1
      intro d
      induction d with
      | zero => intro a _; exact le_rfl
      | succ d ih =>
        intro a ha
        have hstep := (hcond ⟨a + d, by omega⟩).1
        exact le_trans (ih a (by omega)) hstep
    have hltP_eq : ∀ i j : Fin n, i < j → κ (π.symm i) = κ (π.symm j) →
        ltP G (π.symm i) (π.symm j) := by
      intro i j hij heq
      suffices ∀ d : ℕ, 0 < d → ∀ a : ℕ, (ha : a + d < n) →
          κ (π.symm ⟨a, by omega⟩) = κ (π.symm ⟨a + d, ha⟩) →
          ltP G (π.symm ⟨a, by omega⟩) (π.symm ⟨a + d, ha⟩) by
        have h1 := this (j.val - i.val) (by omega) i.val (by omega)
        have heq1 : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
        have heq2 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp only; omega)
        rw [heq1, heq2] at h1
        exact h1 heq
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        intro a ha heq_d
        have hnot_des : (⟨a + d, by omega⟩ : Fin (n - 1)) ∉ desG G π.symm := by
          intro hmem
          have hlt_step := (hcond ⟨a + d, by omega⟩).2 hmem
          have hfin : (⟨a + d + 1, by omega⟩ : Fin n) = ⟨a + (d + 1), ha⟩ := Fin.ext (by dsimp only; omega)
          have hle_prev := hmono ⟨a, by omega⟩ ⟨a + d, by omega⟩ (by simp [Fin.le_def])
          dsimp only at hlt_step
          rw [hfin] at hlt_step
          omega
        have hstep_ltP : ltP G (π.symm ⟨a + d, by omega⟩) (π.symm ⟨a + d + 1, ha⟩) := by
          simp only [desG, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot_des
          have hne : π.symm ⟨a + d, by omega⟩ ≠ π.symm ⟨a + d + 1, ha⟩ := fun h => by
            have := congrArg Fin.val (π.symm.injective h); dsimp only at this; omega
          have hlt' : π.symm ⟨a + d, by omega⟩ < π.symm ⟨a + d + 1, ha⟩ :=
            lt_of_le_of_ne (not_lt.mp hnot_des.1) hne
          exact ⟨hlt', hnot_des.2⟩
        cases d with
        | zero => exact hstep_ltP
        | succ d' =>
          have hmid_le1 := hmono ⟨a, by omega⟩ ⟨a + (d' + 1), by omega⟩ (by simp [Fin.le_def])
          have hmid_le2 := hmono ⟨a + (d' + 1), by omega⟩ ⟨a + (d' + 1 + 1), ha⟩ (by simp [Fin.le_def])
          have hmid_eq : κ (π.symm ⟨a, by omega⟩) = κ (π.symm ⟨a + (d' + 1), by omega⟩) := by omega
          exact ltP_trans hG (ih (Nat.succ_pos _) a (by omega) hmid_eq) hstep_ltP
    have hprop : ProperColoring G κ := by
      intro x y hadj heq
      have hne : x ≠ y := fun h => G.loopless.irrefl x (h ▸ hadj)
      have hne_pi : π x ≠ π y := fun h => hne (π.injective h)
      rcases lt_or_gt_of_ne hne_pi with hlt | hgt
      · have hP := hltP_eq (π x) (π y) hlt (by simpa using heq)
        simp only [Equiv.symm_apply_apply] at hP
        exact hP.2 hadj
      · have hP := hltP_eq (π y) (π x) hgt (by simpa using heq.symm)
        simp only [Equiv.symm_apply_apply] at hP
        exact hP.2 (G.symm.symm _ _ hadj)
    refine ⟨hprop, perm_eq_of_lt_iff (stdPerm κ) π fun u v => ?_⟩
    rw [stdPerm_lt_iff]
    have hfwd : ∀ a b : Fin n, π a < π b → lexLt κ a b := by
      intro a b hab
      have hle : κ a ≤ κ b := by simpa using hmono (π a) (π b) (le_of_lt hab)
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hP := hltP_eq (π a) (π b) hab (by simpa using heq)
        simp only [Equiv.symm_apply_apply] at hP
        exact Or.inr ⟨heq, hP.1⟩
      · exact Or.inl hlt
    constructor
    · intro hlex
      have hne : u ≠ v := fun h => by subst h; exact lexLt_irrefl κ u hlex
      rcases lt_or_gt_of_ne (fun h => hne (π.injective h)) with h | h
      · exact h
      · exfalso
        have hlex2 := hfwd v u h
        exact lexLt_irrefl κ u (lexLt_trans κ hlex hlex2)
    · exact hfwd u v

/-- Given `e : ℕ →₀ ℕ` with `(compOfMonomial e).sum = n`, the unique weakly increasing coloring
`Fin n → ℕ` with content `e`, together with the characterization of its strict increase positions. -/
lemma exists_unique_monotone_coloring {n : ℕ} (e : ℕ →₀ ℕ) (hsum : (compOfMonomial e).sum = n) :
    let β : Composition n := ⟨compOfMonomial e, compOfMonomial_pos e, hsum⟩
    ∃ c0 : Fin n → ℕ,
      coloringContent c0 = e ∧
      (∀ r : Fin (n - 1), c0 ⟨r.val, by omega⟩ ≤ c0 ⟨r.val + 1, by omega⟩) ∧
      (∀ r : Fin (n - 1), c0 ⟨r.val, by omega⟩ < c0 ⟨r.val + 1, by omega⟩ ↔ r ∈ β.cset) ∧
      (∀ c : Fin n → ℕ, coloringContent c = e →
        (∀ r : Fin (n - 1), c ⟨r.val, by omega⟩ ≤ c ⟨r.val + 1, by omega⟩) → c = c0) := by
  intro β
  set l := e.support.sort (· ≤ ·)
  have hl_len : l.length = β.parts.length := by simp [β, compOfMonomial, l]
  have hl_sorted : l.Pairwise (· < ·) := Composition.sort_pairwise_lt e.support
  have hβ_part : ∀ t : Fin β.parts.length, β.parts[t.val] = e (l[t.val]'(hl_len.symm ▸ t.isLt)) := by
    intro t; simp [β, compOfMonomial, l]
  let blockOf (i : Fin n) : Fin β.parts.length := Classical.choose (β.exists_unique_block i.isLt)
  have hblockOf_spec : ∀ i : Fin n,
      β.blockStart (blockOf i).val ≤ i.val ∧ i.val < β.blockEnd (blockOf i).val :=
    fun i => (Classical.choose_spec (β.exists_unique_block i.isLt)).1
  have hblockOf_eq : ∀ (i : Fin n) (t : Fin β.parts.length),
      β.blockStart t.val ≤ i.val → i.val < β.blockEnd t.val → blockOf i = t := by
    intro i t h1 h2
    obtain ⟨_, _, huniq⟩ := β.exists_unique_block i.isLt
    exact (huniq (blockOf i) (hblockOf_spec i)).trans (huniq t ⟨h1, h2⟩).symm
  let c0 : Fin n → ℕ := fun i => l[(blockOf i).val]'(hl_len.symm ▸ (blockOf i).isLt)
  have hmono_b : Monotone blockOf := by
    intro i j hij
    by_contra hgt
    have hlt : blockOf j < blockOf i := lt_of_not_ge hgt
    have hi := hblockOf_spec i
    have hj := hblockOf_spec j
    have hle := β.blockStart_mono (Nat.succ_le_of_lt hlt)
    rw [β.blockStart_succ] at hle
    have hij' : i.val ≤ j.val := hij
    omega
  have hc0_cont : coloringContent c0 = e := by
    ext x
    rw [coloringContent_apply]
    by_cases hx : x ∈ e.support
    · have hx_l : x ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hx
      obtain ⟨t, ht_lt, hlt_eq⟩ := List.getElem_of_mem hx_l
      let tFin : Fin β.parts.length := ⟨t, hl_len ▸ ht_lt⟩
      have hfilt : Finset.univ.filter (fun i : Fin n => c0 i = x) =
          Finset.univ.filter (fun i : Fin n =>
            β.blockStart tFin.val ≤ i.val ∧ i.val < β.blockEnd tFin.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c0]
        constructor
        · intro heq
          have hnd : l.Nodup := e.support.sort_nodup (· ≤ ·)
          have hidx : (blockOf i).val = t :=
            (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hlt_eq.symm)
          have hbt : blockOf i = tFin := Fin.ext hidx
          rw [← hbt]
          exact hblockOf_spec i
        · rintro ⟨h1, h2⟩
          have hbt := hblockOf_eq i tFin h1 h2
          have hidx : (blockOf i).val = t := congrArg Fin.val hbt
          simp only [hidx, hlt_eq]
      rw [hfilt]
      have hbe := β.blockEnd_eq_add tFin.isLt
      have hbn := β.blockEnd_le_n tFin.val
      have hcard : (Finset.univ.filter (fun i : Fin n =>
          β.blockStart tFin.val ≤ i.val ∧ i.val < β.blockEnd tFin.val)).card = β.parts[tFin.val] := by
        trans (Finset.range β.parts[tFin.val]).card
        · refine Finset.card_bij (fun i _ => i.val - β.blockStart tFin.val) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega)
          · intro m hm
            have hm' := Finset.mem_range.mp hm
            exact ⟨⟨β.blockStart tFin.val + m, by omega⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
              by dsimp only; omega⟩
        · exact Finset.card_range _
      rw [hcard, hβ_part tFin]
      simp [tFin, hlt_eq]
    · have hex0 : e x = 0 := Finsupp.notMem_support_iff.mp hx
      rw [hex0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c0] at hi
      have hmem : x ∈ l := hi ▸ List.getElem_mem _
      exact hx ((Finset.mem_sort (· ≤ ·)).mp hmem)
  have hc0_mono : ∀ r : Fin (n - 1), c0 ⟨r.val, by omega⟩ ≤ c0 ⟨r.val + 1, by omega⟩ := by
    intro r
    dsimp only [c0]
    have hle : blockOf ⟨r.val, by omega⟩ ≤ blockOf ⟨r.val + 1, by omega⟩ :=
      hmono_b (by simp [Fin.le_def])
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hv : (blockOf ⟨r.val, by omega⟩).val = (blockOf ⟨r.val + 1, by omega⟩).val :=
        congrArg Fin.val heq
      simp [hv]
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hl_sorted) _ _ _ _ hlt)
  have hc0_strict : ∀ r : Fin (n - 1),
      c0 ⟨r.val, by omega⟩ < c0 ⟨r.val + 1, by omega⟩ ↔ r ∈ β.cset := by
    intro r
    let r0 : Fin n := ⟨r.val, by omega⟩
    let r1 : Fin n := ⟨r.val + 1, by omega⟩
    change c0 r0 < c0 r1 ↔ r ∈ β.cset
    set t1 := blockOf r0
    set t2 := blockOf r1
    have h1 : β.blockStart t1.val ≤ r.val ∧ r.val < β.blockEnd t1.val := hblockOf_spec r0
    have h2 : β.blockStart t2.val ≤ r.val + 1 ∧ r.val + 1 < β.blockEnd t2.val := hblockOf_spec r1
    have hle : t1 ≤ t2 := hmono_b (by simp [r0, r1, Fin.le_def])
    constructor
    · intro hlt_c
      have hlt_t : t1 < t2 := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso
          have hv : (blockOf r0).val = (blockOf r1).val := congrArg Fin.val heq
          dsimp only [c0] at hlt_c
          simp only [hv] at hlt_c
          exact lt_irrefl _ hlt_c
        · exact hlt
      rw [Composition.mem_cset_iff]
      refine ⟨t1, ?_⟩
      have hle_b := β.blockStart_mono (Nat.succ_le_of_lt hlt_t)
      rw [β.blockStart_succ] at hle_b
      omega
    · intro hr
      obtain ⟨t, ht⟩ := (β.mem_cset_iff r).mp hr
      have ht1 : t1 = t := hblockOf_eq r0 t
        (by have := β.blockStart_lt_blockEnd t.isLt; dsimp only [r0]; omega)
        (by dsimp only [r0]; omega)
      have hlt_t : t1 < t2 := by
        by_contra hge
        have heq : t1 = t2 := le_antisymm hle (not_lt.mp hge)
        rw [← heq, ht1] at h2
        omega
      exact (List.pairwise_iff_getElem.mp hl_sorted) _ _ _ _ hlt_t
  have hc0_uniq : ∀ c : Fin n → ℕ, coloringContent c = e →
      (∀ r : Fin (n - 1), c ⟨r.val, by omega⟩ ≤ c ⟨r.val + 1, by omega⟩) → c = c0 := by
    intro c hce hc_mono
    have hmono_all : ∀ (f : Fin n → ℕ),
        (∀ r : Fin (n - 1), f ⟨r.val, by omega⟩ ≤ f ⟨r.val + 1, by omega⟩) →
        (List.ofFn f).Pairwise (· ≤ ·) := by
      intro f hf
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      suffices ∀ d : ℕ, ∀ a : ℕ, (ha : a + d < n) → f ⟨a, by omega⟩ ≤ f ⟨a + d, ha⟩ by
        have h1 := this (j - i) i (by omega)
        have heq : (⟨i + (j - i), by omega⟩ : Fin n) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at h1; exact h1
      intro d
      induction d with
      | zero => intro a _; exact le_rfl
      | succ d ih =>
        intro a ha
        exact le_trans (ih a (by omega)) (hf ⟨a + d, by omega⟩)
    have hperm : (List.ofFn c).Perm (List.ofFn c0) := by
      rw [List.perm_iff_count]
      intro x
      have hcnt : ∀ f : Fin n → ℕ, (List.ofFn f).count x = coloringContent f x := by
        intro f
        rw [coloringContent_apply, List.count_eq_countP, List.countP_eq_length_filter]
        have h1 : (List.ofFn f).filter (fun a => a == x) =
            ((List.finRange n).filter (fun i => f i == x)).map f := by
          rw [List.ofFn_eq_map, List.filter_map]; rfl
        rw [h1, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext i; simp
      rw [hcnt c, hcnt c0, hce, hc0_cont]
    have hlist_eq : List.ofFn c = List.ofFn c0 :=
      List.Perm.eq_of_pairwise' (hmono_all c hc_mono) (hmono_all c0 hc0_mono) hperm
    funext i
    have hget := congrArg (fun L : List ℕ => L[i.val]?) hlist_eq
    rw [List.getElem?_eq_getElem (by simp : i.val < (List.ofFn c).length),
        List.getElem?_eq_getElem (by simp : i.val < (List.ofFn c0).length)] at hget
    simpa [List.getElem_ofFn] using hget
  exact ⟨c0, hc0_cont, hc0_mono, hc0_strict, hc0_uniq⟩

/-- Fundamental expansion of `R_{G, S}[X]` before applying `ω` (Eq. in proof of Lemma 3.1). -/
lemma R_G_S_fundamental (R : Type*) [CommRing R] {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) (S : Finset (Fin n × Fin n)) :
    R_G_S_over R G S =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          coInvSetColor G (permColor π) = edgeSet G \ S),
        L_basis R n (desG G π.symm) := by
  ext e
  rw [coeff_R_G_S_over, map_sum]
  by_cases hsum : (compOfMonomial e).sum = n
  · set β : Composition n := ⟨compOfMonomial e, compOfMonomial_pos e, hsum⟩
    have hL_coeff : ∀ T : Finset (Fin (n - 1)),
        MvPowerSeries.coeff e (L_basis R n T) = if T ⊆ β.cset then 1 else 0 := by
      intro T
      have hq := (L_basis_isQSym (R := R) n T).2 e (canonMonomial β)
        (by rw [compOfMonomial_canonMonomial])
      rw [hq, coeff_canonMonomial_L_basis]
    simp only [hL_coeff]
    rw [Finset.sum_boole]
    congr 1
    obtain ⟨c0, hc0_cont, hc0_mono, hc0_strict, hc0_uniq⟩ := exists_unique_monotone_coloring e hsum
    refine Finset.card_bij (fun f _ => stdPerm (liftColor f)) ?_ ?_ ?_
    · intro f hf
      simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(coInvSetColor_stdPerm G hf.2.1).trans hf.2.2, ?_⟩
      have hcond := (proper_and_stdPerm_iff hG (stdPerm (liftColor f)) (liftColor f)).mp ⟨hf.2.1, rfl⟩
      have hcomp_eq : liftColor f ∘ (stdPerm (liftColor f)).symm = c0 :=
        hc0_uniq _ ((coloringContent_comp_perm _ _).trans hf.1) (fun r => (hcond r).1)
      intro r hr
      rw [← hc0_strict r, ← hcomp_eq]
      exact (hcond r).2 hr
    · intro f1 hf1 f2 hf2 heq
      simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      have h1 := (proper_and_stdPerm_iff hG (stdPerm (liftColor f1)) (liftColor f1)).mp ⟨hf1.2.1, rfl⟩
      have h2 := (proper_and_stdPerm_iff hG (stdPerm (liftColor f1)) (liftColor f2)).mp ⟨hf2.2.1, heq.symm⟩
      have hc1 : liftColor f1 ∘ (stdPerm (liftColor f1)).symm = c0 :=
        hc0_uniq _ ((coloringContent_comp_perm _ _).trans hf1.1) (fun r => (h1 r).1)
      have hc2 : liftColor f2 ∘ (stdPerm (liftColor f1)).symm = c0 :=
        hc0_uniq _ ((coloringContent_comp_perm _ _).trans hf2.1) (fun r => (h2 r).1)
      funext i
      apply Subtype.ext
      have h3 := congrFun (hc1.trans hc2.symm) (stdPerm (liftColor f1) i)
      simpa [liftColor] using h3
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      let κ : Fin n → ℕ := c0 ∘ π
      have hκ_cont : coloringContent κ = e :=
        (coloringContent_comp_perm c0 π).trans hc0_cont
      have hκ_p : ProperColoring G κ ∧ stdPerm κ = π := by
        rw [proper_and_stdPerm_iff hG π κ]
        intro r
        have hcomp : ∀ i : Fin n, κ (π.symm i) = c0 i := fun i => by simp [κ]
        rw [hcomp, hcomp]
        exact ⟨hc0_mono r, fun hr => (hc0_strict r).mpr (hπ.2 hr)⟩
      let f : Fin n → e.support := fun i => ⟨κ i, hκ_cont ▸ mem_support_coloringContent κ i⟩
      refine ⟨f, ?_, hκ_p.2⟩
      simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlf : liftColor f = κ := rfl
      rw [hlf]
      refine ⟨hκ_cont, hκ_p.1, ?_⟩
      rw [← coInvSetColor_stdPerm G hκ_p.1, hκ_p.2, hπ.1]
  · have hzero_L : ∀ T : Finset (Fin (n - 1)), MvPowerSeries.coeff e (L_basis R n T) = 0 :=
      fun T => (L_basis_isQSym n T).1 e hsum
    simp only [hzero_L, Finset.sum_const_zero]
    suffices hemp : (coloringsWithContent n e).filter (fun f =>
        ProperColoring G (liftColor f) ∧ coInvSetColor G (liftColor f) = edgeSet G \ S) = ∅ by
      simp [hemp]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have hcont : coloringContent (liftColor f) = e :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    exact hsum (hcont ▸ compOfMonomial_coloringContent_sum (liftColor f))

/-- **Lemma 3.1 (Fundamental expansion of `ω R_{G, S}[X]`)**:
for any naturally labelled co-comparability graph `G = Inc(P)` (`n ≥ 1`) and any edge subset
`S ⊆ edgeSet G`,
`ω R_{G, S}[X] = ∑_{σ ∈ S_n, CoInv_G(σ⁻¹) = S} L_{n, widetilde{Des}_G(σ)}`. -/
theorem omega_R_G_S_fundamental (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 0 < n)
    {G : LabelledGraph n} [DecidableRel G.Adj] (hG : IsCoComp G)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ edgeSet G) :
    omegaQSym R n (R_G_S_over R G S) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          coInvSetColor G (permColor σ.symm) = S),
        L_basis R n (desTilde G σ) := by
  rw [R_G_S_fundamental R hG S, omegaQSym_sum]
  symm
  refine Finset.sum_bij (fun σ _ => (σ * Fin.revPerm).symm) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    ext ⟨u, v⟩
    simp only [coInvSetColor, Finset.mem_filter, Finset.mem_sdiff, mem_edgeSet]
    simp only [permColor]
    have hrev : ∀ x : Fin n, ((σ * Fin.revPerm).symm x).val = n - 1 - (σ.symm x).val := by
      intro x
      change (Fin.revPerm.symm (σ.symm x)).val = n - 1 - (σ.symm x).val
      simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
      omega
    constructor
    · rintro ⟨⟨huv, hadj⟩, hlt⟩
      refine ⟨⟨huv, hadj⟩, fun hmem => ?_⟩
      rw [← hσ] at hmem
      have hco := (Finset.mem_filter.mp hmem).2
      simp only [permColor] at hco
      rw [hrev u, hrev v] at hlt
      have := (σ.symm u).isLt; have := (σ.symm v).isLt
      omega
    · rintro ⟨⟨huv, hadj⟩, hnot⟩
      refine ⟨⟨huv, hadj⟩, ?_⟩
      rw [hrev u, hrev v]
      have hne : σ.symm u ≠ σ.symm v := fun h => by
        have := σ.symm.injective h; subst this; exact lt_irrefl _ huv
      have hnlt : ¬ (σ.symm u).val < (σ.symm v).val := fun h => by
        apply hnot
        rw [← hσ]
        exact Finset.mem_filter.mpr ⟨(mem_edgeSet G).mpr ⟨huv, hadj⟩, h⟩
      have hnev : (σ.symm u).val ≠ (σ.symm v).val := fun h => hne (Fin.ext h)
      have := (σ.symm u).isLt; have := (σ.symm v).isLt
      omega
  · intro σ1 _ σ2 _ heq
    have h1 := Equiv.symm_bijective.injective heq
    exact mul_right_cancel h1
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    let σ : Equiv.Perm (Fin n) := π.symm * Fin.revPerm
    have hπ_eq : (σ * Fin.revPerm).symm = π := by
      have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
        ext x; simp [Fin.revPerm_apply]
      dsimp only [σ]
      rw [mul_assoc, hrr, mul_one, Equiv.symm_symm]
    refine ⟨σ, ?_, hπ_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hco_pi : coInvSetColor G (permColor π) = edgeSet G \ coInvSetColor G (permColor σ.symm) := by
      ext ⟨u, v⟩
      simp only [coInvSetColor, Finset.mem_filter, Finset.mem_sdiff, mem_edgeSet]
      simp only [permColor]
      have hσs : ∀ x : Fin n, (σ.symm x).val = n - 1 - (π x).val := by
        intro x
        change (Fin.revPerm.symm (π x)).val = n - 1 - (π x).val
        simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
        omega
      constructor
      · rintro ⟨⟨huv, hadj⟩, hlt⟩
        refine ⟨⟨huv, hadj⟩, fun h => ?_⟩
        have hgt := h.2
        rw [hσs u, hσs v] at hgt
        have := (π u).isLt; have := (π v).isLt; omega
      · rintro ⟨⟨huv, hadj⟩, hnot⟩
        refine ⟨⟨huv, hadj⟩, ?_⟩
        have hne : (π u).val ≠ (π v).val := fun h => by
          have := π.injective (Fin.ext h); subst this; exact lt_irrefl _ huv
        by_contra hge
        apply hnot
        refine ⟨⟨huv, hadj⟩, ?_⟩
        rw [hσs u, hσs v]
        have := (π u).isLt; have := (π v).isLt; omega
    have h1 : edgeSet G \ coInvSetColor G (permColor σ.symm) = edgeSet G \ S :=
      hco_pi.symm.trans hπ
    have h2 := congrArg (fun T => edgeSet G \ T) h1
    rw [Finset.sdiff_sdiff_eq_self (coInvSetColor_subset_edgeSet G _),
        Finset.sdiff_sdiff_eq_self hS] at h2
    exact h2
  · intro σ _
    rw [omegaQSym_L_basis R hn]
    congr 1
    ext r
    simp only [mem_desTilde_iff, mem_omegaSet_iff, desG, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.symm_symm, Equiv.Perm.mul_apply, Fin.revPerm_apply]
    have hr1 : Fin.rev (⟨(Fin.rev r).val, by omega⟩ : Fin n) = ⟨r.val + 1, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    have hr2 : Fin.rev (⟨(Fin.rev r).val + 1, by omega⟩ : Fin n) = ⟨r.val, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    rw [hr1, hr2]
    have hne : σ ⟨r.val + 1, by omega⟩ ≠ σ ⟨r.val, by omega⟩ := fun h => by
      have := congrArg Fin.val (σ.injective h); dsimp only at this; omega
    simp only [ltP, not_or]
    constructor
    · rintro ⟨hlt, hnadj⟩
      exact ⟨not_lt.mpr (le_of_lt hlt), hnadj⟩
    · rintro ⟨hnlt, hnadj⟩
      exact ⟨lt_of_le_of_ne (not_lt.mp hnlt) hne, hnadj⟩

/-! ## Theorem 1 (Conjecture 11.4) and Corollary 2 (Conjecture 11.1) -/

/-- Polymorphic version of Theorem 1 (Conjecture 11.4) over any `[CommRing R] [Algebra ℚ R]`. -/
theorem conj_11_4_over (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 0 < n)
    {G : LabelledGraph n} [DecidableRel G.Adj] (hG : IsCoComp G)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ edgeSet G) :
    omegaQSym R n (R_G_S_over R G S) =
      ∑ α : Composition n,
        (algebraMap ℚ R
          ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
            (α.zComp : ℚ))) •
          Psi_basis R α := by
  rw [omega_R_G_S_fundamental R hn hG hS]
  conv_lhs =>
    arg 2; ext σ
    rw [alexandersson_sulzgruber R (desTilde G σ)]
  have hswap :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => coInvSetColor G (permColor σ.symm) = S),
        ∑ α ∈ Finset.univ.filter (fun α : Composition n => α.IsUnimodalSet (desTilde G σ)),
          (algebraMap ℚ R (((-1 : ℚ) ^ (desTilde G σ \ α.cset).card) / (α.zComp : ℚ))) • Psi_basis R α =
      ∑ α : Composition n,
        (algebraMap ℚ R
          ((∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              coInvSetColor G (permColor σ.symm) = S ∧ α.IsUnimodalSet (desTilde G σ)),
            (-1 : ℚ) ^ (desTilde G σ \ α.cset).card) / (α.zComp : ℚ))) •
          Psi_basis R α := by
    have h1 :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => coInvSetColor G (permColor σ.symm) = S),
          ∑ α ∈ Finset.univ.filter (fun α : Composition n => α.IsUnimodalSet (desTilde G σ)),
            (algebraMap ℚ R (((-1 : ℚ) ^ (desTilde G σ \ α.cset).card) / (α.zComp : ℚ))) • Psi_basis R α =
        ∑ σ : Equiv.Perm (Fin n), ∑ α : Composition n,
          (if coInvSetColor G (permColor σ.symm) = S ∧ α.IsUnimodalSet (desTilde G σ) then
            algebraMap ℚ R (((-1 : ℚ) ^ (desTilde G σ \ α.cset).card) / (α.zComp : ℚ))
          else 0) • Psi_basis R α := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hSσ : coInvSetColor G (permColor σ.symm) = S
      · rw [ite_eq_left hSσ, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro α _; by_cases hU : α.IsUnimodalSet (desTilde G σ) <;> simp [hSσ, hU]
      · rw [ite_eq_right hSσ]
        symm; apply Finset.sum_eq_zero; intro α _; simp [hSσ]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    rw [← Finset.sum_smul]
    congr 1
    simp only [div_eq_mul_inv, Finset.sum_mul, map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _; split_ifs <;> simp
  rw [hswap]
  apply Finset.sum_congr rfl
  intro α _
  rw [sum_unimodal_sign_eq_card_N hG S α]

/-- **Theorem 1 (Proof of Conjecture 11.4 of D'Adderio-Riccardi-Siconolfi)** for EVERY
naturally labelled co-comparability graph `G = Inc(P)`:
`ω R_{G, S}[X] = ∑_{α ⊨ n} (#{σ ∈ N_{G, α} | CoInv_G(σ⁻¹) = S} / z_α) Ψ_α`. -/
theorem conj_11_4_cocomp {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) {S : Finset (Fin n × Fin n)} (hS : S ⊆ edgeSet G) :
    omegaQSym ℚ n (R_G_S G S) =
      ∑ α : Composition n,
        ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
          (α.zComp : ℚ)) •
          Psi_basis ℚ α := by
  simpa using conj_11_4_over ℚ hn hG hS

/-- **Theorem 1 (Conjecture 11.4)** specialized to all interval graphs `G ∈ IG_n`. -/
theorem conj_11_4_interval {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsIntervalGraph G) {S : Finset (Fin n × Fin n)} (hS : S ⊆ edgeSet G) :
    omegaQSym ℚ n (R_G_S G S) =
      ∑ α : Composition n,
        ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
          (α.zComp : ℚ)) •
          Psi_basis ℚ α :=
  conj_11_4_cocomp hn hG.toCoComp hS

/-- **Corollary 2 (Proof of Conjecture 11.1 of D'Adderio-Riccardi-Siconolfi)** for EVERY
naturally labelled co-comparability graph `G = Inc(P)`:
`ω χ_G[X; q] = ∑_{α ⊨ n} (N_{G, α}(q) / z_α) Ψ_α`. -/
theorem conj_11_1_cocomp {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ α : Composition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α) •
          Psi_basis (Polynomial ℚ) α := by
  rw [chiG_eq_sum_R_G_S, omegaQSym_sum]
  have hterm : ∀ S ∈ (edgeSet G).powerset,
      omegaQSym (Polynomial ℚ) n
        (((Polynomial.X : Polynomial ℚ) ^ ((edgeSet G).card - S.card)) •
          R_G_S_over (Polynomial ℚ) G S) =
      ∑ α : Composition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) *
          ∑ σ ∈ (NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S),
            (Polynomial.X : Polynomial ℚ) ^ (invTilde G σ)) •
          Psi_basis (Polynomial ℚ) α := by
    intro S hS
    have hSsub : S ⊆ edgeSet G := Finset.mem_powerset.mp hS
    rw [omegaQSym_smul, conj_11_4_over (Polynomial ℚ) hn hG hSsub, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [smul_smul]
    congr 1
    have hconst : ∀ σ ∈ (NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S),
        (Polynomial.X : Polynomial ℚ) ^ (invTilde G σ) =
          (Polynomial.X : Polynomial ℚ) ^ ((edgeSet G).card - S.card) := by
      intro σ hσ
      rw [invTilde_eq_card_sub_coInv, coInvCountColor, (Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hdiv :
        algebraMap ℚ (Polynomial ℚ)
          ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
            (α.zComp : ℚ)) =
        algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) *
          (((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : Polynomial ℚ) := by
      rw [show ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
          (α.zComp : ℚ)) = (1 / (α.zComp : ℚ)) *
            (((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) by ring,
          map_mul]
      simp
    rw [hdiv]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  congr 2
  unfold NPolyQ
  exact Finset.sum_fiberwise_of_maps_to
    (f := fun σ : Equiv.Perm (Fin n) => (Polynomial.X : Polynomial ℚ) ^ (invTilde G σ))
    (g := fun σ : Equiv.Perm (Fin n) => coInvSetColor G (permColor σ.symm))
    (t := (edgeSet G).powerset)
    (fun σ _ => Finset.mem_powerset.mpr (coInvSetColor_subset_edgeSet G _))

/-- **Corollary 2 (Conjecture 11.1)** specialized to all interval graphs `G ∈ IG_n`. -/
theorem conj_11_1_interval {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsIntervalGraph G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ α : Composition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α) •
          Psi_basis (Polynomial ℚ) α :=
  conj_11_1_cocomp hn hG.toCoComp

/-! ## Shareshian-Wachs Theorem 4.5: Symmetry of `χ_G[X; q]` on Dyck Graphs -/

/-- Lift a permutation of `Fin N` to a permutation of `ℕ` fixing all `x ≥ N`. -/
def liftFinPerm {N : ℕ} (ρ : Equiv.Perm (Fin N)) : Equiv.Perm ℕ where
  toFun x := if hx : x < N then (ρ ⟨x, hx⟩).val else x
  invFun y := if hy : y < N then (ρ.symm ⟨y, hy⟩).val else y
  left_inv x := by
    by_cases hx : x < N
    · simp [hx]
    · simp [hx]
  right_inv y := by
    by_cases hy : y < N
    · simp [hy]
    · simp [hy]

lemma liftFinPerm_apply {N : ℕ} (ρ : Equiv.Perm (Fin N)) (x : ℕ) :
    liftFinPerm ρ x = if hx : x < N then (ρ ⟨x, hx⟩).val else x := rfl

lemma liftFinPerm_one (N : ℕ) : liftFinPerm (1 : Equiv.Perm (Fin N)) = 1 := by
  ext x; rw [liftFinPerm_apply]; split_ifs <;> rfl

lemma liftFinPerm_mul {N : ℕ} (ρ1 ρ2 : Equiv.Perm (Fin N)) :
    liftFinPerm (ρ1 * ρ2) = liftFinPerm ρ1 * liftFinPerm ρ2 := by
  ext x
  simp only [Equiv.Perm.mul_apply, liftFinPerm_apply]
  by_cases hx : x < N
  · simp only [hx, dite_true, (ρ2 ⟨x, hx⟩).isLt]
  · simp [hx]

lemma liftFinPerm_swap {N : ℕ} (c : ℕ) (hc : c + 1 < N) :
    liftFinPerm (Equiv.swap (⟨c, by omega⟩ : Fin N) ⟨c + 1, hc⟩) = Equiv.swap c (c + 1) := by
  ext x
  rw [liftFinPerm_apply]
  by_cases hx : x < N
  · rw [dite_eq_left hx]
    by_cases hxc : x = c
    · subst hxc
      have h1 : (⟨x, hx⟩ : Fin N) = ⟨x, by omega⟩ := Fin.ext rfl
      rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hxc1 : x = c + 1
      · subst hxc1
        have h1 : (⟨c + 1, hx⟩ : Fin N) = ⟨c + 1, hc⟩ := Fin.ext rfl
        rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · have hne1 : (⟨x, hx⟩ : Fin N) ≠ ⟨c, by omega⟩ := fun h => hxc (congrArg Fin.val h)
        have hne2 : (⟨x, hx⟩ : Fin N) ≠ ⟨c + 1, hc⟩ := fun h => hxc1 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hxc hxc1]
  · rw [dite_eq_right hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- Number of inversions of `ρ : Equiv.Perm (Fin N)`. -/
def permInvCount {N : ℕ} (ρ : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2 ∧ ρ p.2 < ρ p.1)).card

/-- Reduction: if a power series `F` is invariant under every adjacent swap `Equiv.swap c (c + 1)`,
then `F` is invariant under every variable permutation `π : Equiv.Perm ℕ`. -/
lemma coeff_mapDomain_eq_of_adj_swap {R : Type*} [CommRing R] {F : MvPowerSeries ℕ R}
    (hadj : ∀ (c : ℕ) (e : ℕ →₀ ℕ),
      MvPowerSeries.coeff (e.mapDomain (Equiv.swap c (c + 1))) F = MvPowerSeries.coeff e F)
    (π : Equiv.Perm ℕ) (e : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (e.mapDomain π) F = MvPowerSeries.coeff e F := by
  have hfin : ∀ (N : ℕ) (ρ : Equiv.Perm (Fin N)) (e' : ℕ →₀ ℕ),
      MvPowerSeries.coeff (e'.mapDomain (liftFinPerm ρ)) F = MvPowerSeries.coeff e' F := by
    intro N ρ
    induction hinv : permInvCount ρ using Nat.strong_induction_on generalizing ρ with
    | ind m ih =>
      intro e'
      by_cases hm : m = 0
      · have hzero : permInvCount ρ = 0 := hinv.trans hm
        have hmono : ∀ i j : Fin N, i < j → ρ i < ρ j := by
          intro i j hij
          by_contra hge
          have hne : ρ i ≠ ρ j := fun h => ne_of_lt hij (ρ.injective h)
          have hlt : ρ j < ρ i := lt_of_le_of_ne (not_lt.mp hge) hne.symm
          have hpos : 0 < permInvCount ρ :=
            Finset.card_pos.mpr ⟨(i, j), by simp [hij, hlt]⟩
          omega
        have hρ1 : ρ = 1 := perm_eq_of_lt_iff ρ 1 fun i j => by
          simp only [Equiv.Perm.one_apply]
          constructor
          · intro hlt
            rcases lt_trichotomy i j with hij | rfl | hji
            · exact hij
            · exact absurd hlt (lt_irrefl _)
            · exact absurd (hmono j i hji) (lt_asymm hlt)
          · exact hmono i j
        rw [hρ1, liftFinPerm_one]
        have hid : e'.mapDomain (1 : Equiv.Perm ℕ) = e' := by
          ext x; rw [Finsupp.mapDomain_equiv_apply]; rfl
        rw [hid]
      · have hpos : 0 < permInvCount ρ := by omega
        have hex : ∃ c : ℕ, ∃ hc : c + 1 < N, ρ ⟨c + 1, hc⟩ < ρ ⟨c, by omega⟩ := by
          by_contra hno
          push Not at hno
          have hstep : ∀ c : ℕ, (hc : c + 1 < N) → ρ ⟨c, by omega⟩ < ρ ⟨c + 1, hc⟩ := by
            intro c hc
            have hle := hno c hc
            have hne : ρ ⟨c, by omega⟩ ≠ ρ ⟨c + 1, hc⟩ := fun h => by
              have := congrArg Fin.val (ρ.injective h); dsimp only at this; omega
            exact lt_of_le_of_ne hle hne
          have hmono : ∀ i j : Fin N, i < j → ρ i < ρ j := by
            intro i j hij
            suffices ∀ d : ℕ, 0 < d → ∀ a : ℕ, (ha : a + d < N) →
                ρ ⟨a, by omega⟩ < ρ ⟨a + d, ha⟩ by
              have h1 := this (j.val - i.val) (by omega) i.val (by omega)
              have heq1 : (⟨i.val, by omega⟩ : Fin N) = i := Fin.ext rfl
              have heq2 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin N) = j :=
                Fin.ext (by dsimp only; omega)
              rw [heq1, heq2] at h1; exact h1
            intro d hd
            induction d with
            | zero => omega
            | succ d ihd =>
              intro a ha
              cases d with
              | zero => exact hstep a ha
              | succ d' => exact lt_trans (ihd (Nat.succ_pos _) a (by omega)) (hstep (a + (d' + 1)) ha)
          obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp hpos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
          exact lt_asymm (hmono i j hij.1) hij.2
        obtain ⟨c, hc, hdesc⟩ := hex
        let s : Equiv.Perm (Fin N) := Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩
        let ρ' : Equiv.Perm (Fin N) := ρ * s
        have hlt_inv : permInvCount ρ' < permInvCount ρ := by
          let invSet (τ : Equiv.Perm (Fin N)) :=
            Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2 ∧ τ p.2 < τ p.1)
          have hcard_lt : (invSet ρ').card < (invSet ρ).card := by
            have hss : (invSet ρ').image (fun p => (s p.1, s p.2)) ⊂ invSet ρ := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨(⟨c, by omega⟩, ⟨c + 1, hc⟩), ?_, ?_⟩
                · simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, hdesc, and_true]
                  exact Nat.lt_succ_self c
                · simp only [Finset.mem_image, not_exists, not_and]
                  intro p hp heq
                  have hp1 : p.1 = ⟨c + 1, hc⟩ := by
                    have h1 := congrArg (fun q : Fin N × Fin N => s q.1) heq
                    simpa [s] using h1
                  have hp2 : p.2 = ⟨c, by omega⟩ := by
                    have h2 := congrArg (fun q : Fin N × Fin N => s q.2) heq
                    simpa [s] using h2
                  have hlt_p := (Finset.mem_filter.mp hp).2.1
                  rw [hp1, hp2] at hlt_p
                  have : c + 1 < c := hlt_p
                  omega
              · intro q hq
                rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
                simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
                simp only [ρ', Equiv.Perm.mul_apply] at hab
                refine ⟨?_, hab.2⟩
                have hne_pair : ¬ (a = ⟨c, by omega⟩ ∧ b = ⟨c + 1, hc⟩) := by
                  rintro ⟨ha, hb⟩
                  rw [ha, hb] at hab
                  simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right] at hab
                  exact lt_asymm hdesc hab.2
                have hs_lt : ∀ x y : Fin N, x < y → ¬ (x = ⟨c, by omega⟩ ∧ y = ⟨c + 1, hc⟩) →
                    s x < s y := by
                  intro x y hxy hnot
                  have hxs : (s x).val = if x.val = c then c + 1 else if x.val = c + 1 then c else x.val := by
                    dsimp only [s]
                    by_cases h1 : x = ⟨c, by omega⟩
                    · rw [h1]; simp
                    · by_cases h2 : x = ⟨c + 1, hc⟩
                      · rw [h2]; simp
                      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                        have hv1 : x.val ≠ c := fun h => h1 (Fin.ext h)
                        have hv2 : x.val ≠ c + 1 := fun h => h2 (Fin.ext h)
                        simp [hv1, hv2]
                  have hys : (s y).val = if y.val = c then c + 1 else if y.val = c + 1 then c else y.val := by
                    dsimp only [s]
                    by_cases h1 : y = ⟨c, by omega⟩
                    · rw [h1]; simp
                    · by_cases h2 : y = ⟨c + 1, hc⟩
                      · rw [h2]; simp
                      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                        have hv1 : y.val ≠ c := fun h => h1 (Fin.ext h)
                        have hv2 : y.val ≠ c + 1 := fun h => h2 (Fin.ext h)
                        simp [hv1, hv2]
                  rw [Fin.lt_def, hxs, hys]
                  have hxyv : x.val < y.val := hxy
                  have hnotv : ¬ (x.val = c ∧ y.val = c + 1) := fun ⟨h1, h2⟩ =>
                    hnot ⟨Fin.ext h1, Fin.ext h2⟩
                  split_ifs <;> omega
                exact hs_lt a b hab.1 hne_pair
            have hinj : Function.Injective (fun p : Fin N × Fin N => (s p.1, s p.2)) :=
              fun a b h => Prod.ext (s.injective (congrArg Prod.fst h)) (s.injective (congrArg Prod.snd h))
            rw [← Finset.card_image_of_injective _ hinj]
            exact Finset.card_lt_card hss
          exact hcard_lt
        have hρ_eq : ρ = ρ' * s := by
          dsimp only [ρ']
          rw [mul_assoc, show s * s = 1 from Equiv.swap_mul_self _ _, mul_one]
        rw [hρ_eq, liftFinPerm_mul, liftFinPerm_swap c hc,
            show e'.mapDomain (liftFinPerm ρ' * Equiv.swap c (c + 1)) =
              (e'.mapDomain (Equiv.swap c (c + 1))).mapDomain (liftFinPerm ρ') by
              rw [Equiv.Perm.coe_mul, ← Finsupp.mapDomain_comp]]
        rw [ih (permInvCount ρ') (hinv ▸ hlt_inv) ρ' rfl, hadj c e']
  -- Restrict `π` to a finite initial segment `Fin N` containing both supports.
  let S := e.support
  let T := (e.mapDomain π).support
  let N := max (S.sup id) (T.sup id) + 1
  have hS_lt : ∀ x ∈ S, x < N := fun x hx =>
    Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hx) (le_max_left _ _))
  have hT_lt : ∀ y ∈ T, y < N := fun y hy =>
    Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hy) (le_max_right _ _))
  let SFin : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => x.val ∈ S)
  let TFin : Finset (Fin N) := Finset.univ.filter (fun y : Fin N => y.val ∈ T)
  have hmem_T : ∀ x : ℕ, x ∈ S ↔ π x ∈ T := fun x => by
    simp only [S, T, Finsupp.mem_support_iff, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
  have hf_bij : ∃ f : SFin ≃ TFin, ∀ x : SFin, (f x).1.val = π x.1.val := by
    let toF : SFin → TFin := fun ⟨x, hx⟩ =>
      ⟨⟨π x.val, hT_lt _ ((hmem_T x.val).mp (Finset.mem_filter.mp hx).2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_T x.val).mp (Finset.mem_filter.mp hx).2⟩⟩
    let invF : TFin → SFin := fun ⟨y, hy⟩ =>
      ⟨⟨π.symm y.val, hS_lt _ ((hmem_T (π.symm y.val)).mpr (by simpa using (Finset.mem_filter.mp hy).2))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmem_T (π.symm y.val)).mpr (by simpa using (Finset.mem_filter.mp hy).2)⟩⟩
    refine ⟨{ toFun := toF, invFun := invF,
              left_inv := fun ⟨x, _⟩ => Subtype.ext (Fin.ext (Equiv.symm_apply_apply π x.val)),
              right_inv := fun ⟨y, _⟩ => Subtype.ext (Fin.ext (Equiv.apply_symm_apply π y.val)) },
            fun _ => rfl⟩
  obtain ⟨f, hf⟩ := hf_bij
  have hcard_compl : Fintype.card (Finset.univ \ SFin : Finset (Fin N)) =
      Fintype.card (Finset.univ \ TFin : Finset (Fin N)) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    have hST : SFin.card = TFin.card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr f
    rw [hST]
  let g : (Finset.univ \ SFin : Finset (Fin N)) ≃ (Finset.univ \ TFin : Finset (Fin N)) :=
    Fintype.equivOfCardEq hcard_compl
  let ρ : Equiv.Perm (Fin N) :=
    { toFun := fun x =>
        if hx : x ∈ SFin then (f ⟨x, hx⟩).1 else (g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
      invFun := fun y =>
        if hy : y ∈ TFin then (f.symm ⟨y, hy⟩).1 else (g.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ SFin
        · simp [hx, (f ⟨x, hx⟩).2]
        · have hnot : (g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 ∉ TFin :=
            (Finset.mem_sdiff.mp (g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
          simp [hx, hnot]
      right_inv := fun y => by
        by_cases hy : y ∈ TFin
        · simp [hy, (f.symm ⟨y, hy⟩).2]
        · have hnot : (g.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ SFin :=
            (Finset.mem_sdiff.mp (g.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
          simp [hy, hnot] }
  have hagree : ∀ x ∈ e.support, liftFinPerm ρ x = π x := by
    intro x hx
    have hxN : x < N := hS_lt x hx
    have hxS : (⟨x, hxN⟩ : Fin N) ∈ SFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    dsimp only [liftFinPerm, Equiv.coe_fn_mk]
    rw [dite_eq_left hxN]
    dsimp only [ρ, Equiv.coe_fn_mk]
    rw [dite_eq_left hxS]
    exact hf ⟨⟨x, hxN⟩, hxS⟩
  have hmap_eq : e.mapDomain π = e.mapDomain (liftFinPerm ρ) := by
    ext y
    rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
    by_cases hy : π.symm y ∈ e.support
    · have h1 : liftFinPerm ρ (π.symm y) = y := by rw [hagree _ hy, Equiv.apply_symm_apply]
      have h2 : (liftFinPerm ρ).symm y = π.symm y := by
        apply (liftFinPerm ρ).injective; rw [Equiv.apply_symm_apply, h1]
      rw [h2]
    · have hy1 : e (π.symm y) = 0 := Finsupp.notMem_support_iff.mp hy
      have hy2 : (liftFinPerm ρ).symm y ∉ e.support := fun hmem => by
        have h1 : π ((liftFinPerm ρ).symm y) = y := by
          rw [← hagree _ hmem, Equiv.apply_symm_apply]
        have h2 : (liftFinPerm ρ).symm y = π.symm y := by
          apply π.injective; rw [Equiv.apply_symm_apply, h1]
        exact hy (h2 ▸ hmem)
      rw [hy1, Finsupp.notMem_support_iff.mp hy2]
  rw [hmap_eq]
  exact hfin N ρ e

/-- The two-color vertex subset `V_c(κ) = {v : Fin n | κ v = c ∨ κ v = c + 1}`. -/
def twoColorSet {n : ℕ} (c : ℕ) (κ : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => κ v = c ∨ κ v = c + 1)

/-- No-jump lemma for Dyck graphs: in any proper coloring `κ` of a Dyck graph `G`,
two vertices in `V_c(κ)` can be adjacent ONLY if they are consecutive in `V_c(κ)`. -/
lemma dyck_twoColor_no_jump {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (c : ℕ) {κ : Fin n → ℕ} (hκ : ProperColoring G κ)
    {u w v : Fin n} (hu : u ∈ twoColorSet c κ) (hw : w ∈ twoColorSet c κ) (hv : v ∈ twoColorSet c κ)
    (huw : u < w) (hwv : w < v) : ¬ G.Adj u v := by
  intro hadj
  have h1 := isDyckGraph_of_lt_lt hG huw hwv hadj
  have hne1 : κ u ≠ κ w := hκ u w h1.1
  have hne2 : κ w ≠ κ v := hκ w v h1.2
  have hne3 : κ u ≠ κ v := hκ u v hadj
  have hcu := (Finset.mem_filter.mp hu).2
  have hcw := (Finset.mem_filter.mp hw).2
  have hcv := (Finset.mem_filter.mp hv).2
  omega

/-- Candidate left-boundary set for index `i` in `V_c(κ)`. -/
def pathCompLeftSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) : Finset ℕ :=
  (Finset.range (i.val + 1)).filter (fun L =>
    L = 0 ∨ (∃ hL : L < m, ¬ G.Adj (enum ⟨L - 1, by omega⟩) (enum ⟨L, hL⟩)))

/-- Candidate right-boundary set for index `i` in `V_c(κ)`. -/
def pathCompRightSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) : Finset ℕ :=
  (Finset.range m).filter (fun R =>
    i.val ≤ R ∧ (R + 1 = m ∨ (∃ hR : R + 1 < m, ¬ G.Adj (enum ⟨R, by omega⟩) (enum ⟨R + 1, hR⟩))))

lemma pathCompLeftSet_nonempty {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) : (pathCompLeftSet G enum i).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), Or.inl rfl⟩⟩

lemma pathCompRightSet_nonempty {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) : (pathCompRightSet G enum i).Nonempty :=
  ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := i.isLt; omega),
    by have := i.isLt; omega, Or.inl (by have := i.isLt; omega)⟩⟩

/-- Left endpoint of the contiguous path component of index `i` in `V_c(κ)`. -/
def pathCompLeft {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) : ℕ :=
  (pathCompLeftSet G enum i).max' (pathCompLeftSet_nonempty G enum i)

/-- Right endpoint of the contiguous path component of index `i` in `V_c(κ)`. -/
def pathCompRight {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) : ℕ :=
  (pathCompRightSet G enum i).min' (pathCompRightSet_nonempty G enum i)

lemma pathCompLeft_le {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) : pathCompLeft G enum i ≤ i.val := by
  have hmem : pathCompLeft G enum i ∈ pathCompLeftSet G enum i :=
    Finset.max'_mem (pathCompLeftSet G enum i) (pathCompLeftSet_nonempty G enum i)
  unfold pathCompLeftSet at hmem
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  omega

lemma le_pathCompRight {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) : i.val ≤ pathCompRight G enum i := by
  have hmem := Finset.min'_mem (pathCompRightSet G enum i) (pathCompRightSet_nonempty G enum i)
  unfold pathCompRightSet at hmem
  exact (Finset.mem_filter.mp hmem).2.1

lemma pathCompRight_lt {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) : pathCompRight G enum i < m := by
  have hmem := Finset.min'_mem (pathCompRightSet G enum i) (pathCompRightSet_nonempty G enum i)
  unfold pathCompRightSet at hmem
  exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1

lemma pathComp_adj_inside {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) {j : ℕ}
    (hj1 : pathCompLeft G enum i ≤ j) (hj2 : j < pathCompRight G enum i) :
    G.Adj (enum ⟨j, lt_trans hj2 (pathCompRight_lt G enum i)⟩)
      (enum ⟨j + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj2) (pathCompRight_lt G enum i)⟩) := by
  by_contra hnadj
  have hj1_lt : j + 1 < m := lt_of_le_of_lt (Nat.succ_le_of_lt hj2) (pathCompRight_lt G enum i)
  by_cases hji : j < i.val
  · have hmem : j + 1 ∈ pathCompLeftSet G enum i :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr ⟨hj1_lt, by simpa using hnadj⟩⟩
    have hle := Finset.le_max' (pathCompLeftSet G enum i) (j + 1) hmem
    change j + 1 ≤ pathCompLeft G enum i at hle
    omega
  · have hmem : j ∈ pathCompRightSet G enum i :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, Or.inr ⟨hj1_lt, hnadj⟩⟩
    have hle := Finset.min'_le (pathCompRightSet G enum i) j hmem
    change pathCompRight G enum i ≤ j at hle
    omega

lemma pathCompLeft_boundary {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) (hpos : 0 < pathCompLeft G enum i) :
    ¬ G.Adj (enum ⟨pathCompLeft G enum i - 1, by have := pathCompLeft_le G enum i; have := i.isLt; omega⟩)
      (enum ⟨pathCompLeft G enum i, by have := pathCompLeft_le G enum i; have := i.isLt; omega⟩) := by
  have hmem := Finset.max'_mem (pathCompLeftSet G enum i) (pathCompLeftSet_nonempty G enum i)
  unfold pathCompLeftSet at hmem
  rcases (Finset.mem_filter.mp hmem).2 with h0 | ⟨_, hnadj⟩
  · change pathCompLeft G enum i = 0 at h0; omega
  · exact hnadj

lemma pathCompRight_boundary {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i : Fin m) (hlt : pathCompRight G enum i + 1 < m) :
    ¬ G.Adj (enum ⟨pathCompRight G enum i, pathCompRight_lt G enum i⟩)
      (enum ⟨pathCompRight G enum i + 1, hlt⟩) := by
  have hmem := Finset.min'_mem (pathCompRightSet G enum i) (pathCompRightSet_nonempty G enum i)
  unfold pathCompRightSet at hmem
  rcases (Finset.mem_filter.mp hmem).2.2 with hend | ⟨_, hnadj⟩
  · change pathCompRight G enum i + 1 = m at hend; omega
  · exact hnadj

lemma pathComp_eq_of_mem {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {m : ℕ} (enum : Fin m ↪o Fin n) (i k : Fin m)
    (hk1 : pathCompLeft G enum i ≤ k.val) (hk2 : k.val ≤ pathCompRight G enum i) :
    pathCompLeft G enum k = pathCompLeft G enum i ∧ pathCompRight G enum k = pathCompRight G enum i := by
  have hL_le : pathCompLeft G enum i ≤ pathCompLeft G enum k := by
    apply Finset.le_max'
    unfold pathCompLeftSet
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    by_cases h0 : pathCompLeft G enum i = 0
    · exact Or.inl h0
    · exact Or.inr ⟨by have := pathCompLeft_le G enum i; have := i.isLt; omega,
        pathCompLeft_boundary G enum i (Nat.pos_of_ne_zero h0)⟩
  have hL_ge : pathCompLeft G enum k ≤ pathCompLeft G enum i := by
    by_contra hgt
    have hpos : 0 < pathCompLeft G enum k := by omega
    have hlt_R : pathCompLeft G enum k - 1 < pathCompRight G enum i := by
      have := pathCompLeft_le G enum k; omega
    have hadj := pathComp_adj_inside G enum i (j := pathCompLeft G enum k - 1) (by omega) hlt_R
    have hnadj := pathCompLeft_boundary G enum k hpos
    have hsub : pathCompLeft G enum k - 1 + 1 = pathCompLeft G enum k := by omega
    simp only [hsub] at hadj
    exact hnadj hadj
  have hR_le : pathCompRight G enum k ≤ pathCompRight G enum i := by
    apply Finset.min'_le
    unfold pathCompRightSet
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨pathCompRight_lt G enum i, hk2, ?_⟩
    by_cases hend : pathCompRight G enum i + 1 = m
    · exact Or.inl hend
    · exact Or.inr ⟨by have := pathCompRight_lt G enum i; omega,
        pathCompRight_boundary G enum i (by have := pathCompRight_lt G enum i; omega)⟩
  have hR_ge : pathCompRight G enum i ≤ pathCompRight G enum k := by
    by_contra hlt
    have hlt_m : pathCompRight G enum k + 1 < m :=
      lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_not_ge hlt)) (pathCompRight_lt G enum i)
    have hadj := pathComp_adj_inside G enum i (j := pathCompRight G enum k)
      (by have := le_pathCompRight G enum k; omega) (lt_of_not_ge hlt)
    exact pathCompRight_boundary G enum k hlt_m hadj
  exact ⟨le_antisymm hL_ge hL_le, le_antisymm hR_le hR_ge⟩

/-- The Shareshian-Wachs color-swap involution `τ_c` on proper colorings of a Dyck graph `G`:
swap `c ↔ c + 1` on every odd-length path component of `G[V_c(κ)]`, and leave even-length
components and all vertices outside `V_c(κ)` unchanged. -/
def swSwapColor {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (c : ℕ) (κ : Fin n → ℕ) :
    Fin n → ℕ :=
  let V := twoColorSet c κ
  let enum : Fin V.card ↪o Fin n := V.orderEmbOfFin rfl
  fun v =>
    if hv : v ∈ V then
      let i : Fin V.card := Classical.choose (show v ∈ Set.range enum by
        rw [Finset.range_orderEmbOfFin]; exact hv)
      let len := pathCompRight G enum i - pathCompLeft G enum i + 1
      if len % 2 = 1 then Equiv.swap c (c + 1) (κ v) else κ v
    else κ v

/-- Exact alternating-interval counting lemma: on an interval `[L, R]` (`L ≤ R < m`) of a
two-coloring `col : Fin m → ℕ` taking values in `{c, c + 1}` with `col j ≠ col (j + 1)` for all
`L ≤ j < R`:
(a) if `R - L + 1` is even, `#c = #(c + 1)` on `[L, R]`;
(b) if `R - L + 1` is odd, swapping `c ↔ c + 1` preserves the number of coinversions
`#{j ∈ [L, R) | col j < col (j + 1)}`. -/
lemma alternating_interval_even_counts {m : ℕ} (c : ℕ) (col : Fin m → ℕ)
    (L R : ℕ) (hLR : L ≤ R) (hRm : R < m)
    (hvals : ∀ j : Fin m, L ≤ j.val → j.val ≤ R → col j = c ∨ col j = c + 1)
    (halt : ∀ j : ℕ, L ≤ j → (hj : j < R) → col ⟨j, by omega⟩ ≠ col ⟨j + 1, by omega⟩)
    (heven : (R - L + 1) % 2 = 0) :
    (Finset.univ.filter (fun j : Fin m => L ≤ j.val ∧ j.val ≤ R ∧ col j = c)).card =
    (Finset.univ.filter (fun j : Fin m => L ≤ j.val ∧ j.val ≤ R ∧ col j = c + 1)).card := by
  have hstep : ∀ j : ℕ, L ≤ j → (hj : j < R) →
      (col ⟨j, by omega⟩ = c ↔ col ⟨j + 1, by omega⟩ = c + 1) := by
    intro j hj1 hj2
    have h1 := hvals ⟨j, by omega⟩ hj1 (le_of_lt hj2)
    have h2 := hvals ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hne := halt j hj1 hj2
    omega
  -- Pair `L + 2t` with `L + 2t + 1` via involution `j ↦ if (j - L) % 2 = 0 then j + 1 else j - 1`.
  refine Finset.card_bij
    (fun j hj =>
      let jv := j.val
      have hj' := (Finset.mem_filter.mp hj).2
      (⟨if (jv - L) % 2 = 0 then jv + 1 else jv - 1, by
        split_ifs <;> omega⟩ : Fin m))
    ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hp : (j.val - L) % 2 = 0
    · simp only [hp, ite_true]
      refine ⟨by omega, by omega, ?_⟩
      exact (hstep j.val hj.1 (by omega)).mp hj.2.2
    · simp only [hp, ite_false]
      refine ⟨by omega, by omega, ?_⟩
      have hval1 := hvals ⟨j.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hne := halt (j.val - 1) (by omega) (by omega)
      have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      rw [hfin] at hne
      omega
  · intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    have hv := congrArg Fin.val heq
    dsimp only at hv
    split_ifs at hv with h1 h2 h2
    · exact Fin.ext (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    let j : Fin m := ⟨if (k.val - L) % 2 = 0 then k.val + 1 else k.val - 1, by
      split_ifs <;> omega⟩
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]
      by_cases hp : (k.val - L) % 2 = 0
      · simp only [hp, ite_true]
        refine ⟨by omega, by omega, ?_⟩
        have hval1 := hvals ⟨k.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hne := halt k.val hk.1 (by omega)
        have hfk : (⟨k.val, by omega⟩ : Fin m) = k := Fin.ext rfl
        rw [hfk] at hne
        omega
      · simp only [hp, ite_false]
        refine ⟨by omega, by omega, ?_⟩
        have hval1 := hvals ⟨k.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hne := halt (k.val - 1) (by omega) (by omega)
        have hfin : (⟨k.val - 1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
        rw [hfin] at hne
        omega
    · ext; dsimp only [j]; split_ifs <;> omega

lemma alternating_interval_odd_coinv {m : ℕ} (c : ℕ) (col : Fin m → ℕ)
    (L R : ℕ) (hLR : L ≤ R) (hRm : R < m)
    (hvals : ∀ j : Fin m, L ≤ j.val → j.val ≤ R → col j = c ∨ col j = c + 1)
    (halt : ∀ j : ℕ, L ≤ j → (hj : j < R) → col ⟨j, by omega⟩ ≠ col ⟨j + 1, by omega⟩)
    (hodd : (R - L + 1) % 2 = 1) :
    (Finset.univ.filter (fun j : Fin m =>
      L ≤ j.val ∧ ∃ hj : j.val < R,
        Equiv.swap c (c + 1) (col j) < Equiv.swap c (c + 1) (col ⟨j.val + 1, by omega⟩))).card =
    (Finset.univ.filter (fun j : Fin m =>
      L ≤ j.val ∧ ∃ hj : j.val < R,
        col j < col ⟨j.val + 1, by omega⟩)).card := by
  have hflip : ∀ j : ℕ, L ≤ j → (hj : j < R) →
      (Equiv.swap c (c + 1) (col ⟨j, by omega⟩) < Equiv.swap c (c + 1) (col ⟨j + 1, by omega⟩) ↔
        col ⟨j + 1, by omega⟩ < col ⟨j, by omega⟩) := by
    intro j hj1 hj2
    have h1 := hvals ⟨j, by omega⟩ hj1 (le_of_lt hj2)
    have h2 := hvals ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hne := halt j hj1 hj2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (h1.trans h2.symm) hne
  have hstep_opp : ∀ j : ℕ, L ≤ j → (hj : j + 1 < R) →
      (col ⟨j + 1, by omega⟩ < col ⟨j, by omega⟩ ↔ col ⟨j + 1, by omega⟩ < col ⟨j + 2, by omega⟩) := by
    intro j hj1 hj2
    have h1 := hvals ⟨j, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have h2 := hvals ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have h3 := hvals ⟨j + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hne1 := halt j hj1 (by omega)
    have hne2 := halt (j + 1) (by omega) hj2
    have hfin2 : (⟨j + 1 + 1, by omega⟩ : Fin m) = ⟨j + 2, by omega⟩ := Fin.ext rfl
    rw [hfin2] at hne2
    omega
  refine Finset.card_bij
    (fun (j : Fin m) hj =>
      have hj' := (Finset.mem_filter.mp hj).2
      have hL : L ≤ j.val := hj'.1
      have hR : j.val < R := hj'.2.choose
      (⟨if (j.val - L) % 2 = 0 then j.val + 1 else j.val - 1, by
        split_ifs <;> omega⟩ : Fin m))
    ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with ⟨hL, hR, hlt⟩
    have hgt : col ⟨j.val + 1, by omega⟩ < col j := (hflip j.val hL hR).mp hlt
    by_cases hp : (j.val - L) % 2 = 0
    · simp only [hp, ite_true]
      refine ⟨by omega, by omega, ?_⟩
      exact (hstep_opp j.val hL (by omega)).mp hgt
    · simp only [hp, ite_false]
      refine ⟨by omega, by omega, ?_⟩
      have hval1 := hvals ⟨j.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hval2 := hvals j hL (le_of_lt hR)
      have hval3 := hvals ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hne1 := halt (j.val - 1) (by omega) (by omega)
      have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      rw [hfin] at hne1 ⊢
      omega
  · intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    rcases hj1 with ⟨hL1, hR1, _⟩
    rcases hj2 with ⟨hL2, hR2, _⟩
    have hv := congrArg Fin.val heq
    dsimp only at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨hL, hR, hlt⟩
    let j : Fin m := ⟨if (k.val - L) % 2 = 0 then k.val + 1 else k.val - 1, by
      split_ifs <;> omega⟩
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]
      by_cases hp : (k.val - L) % 2 = 0
      · simp only [hp, ite_true]
        refine ⟨by omega, by omega, ?_⟩
        rw [hflip (k.val + 1) (by omega) (by omega)]
        have hval1 := hvals k hL (le_of_lt hR)
        have hval2 := hvals ⟨k.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hval3 := hvals ⟨k.val + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hne2 := halt (k.val + 1) (by omega) (by omega)
        have hfin2 : (⟨k.val + 1 + 1, by omega⟩ : Fin m) = ⟨k.val + 2, by omega⟩ := Fin.ext rfl
        rw [hfin2] at hne2 ⊢
        omega
      · simp only [hp, ite_false]
        refine ⟨by omega, by omega, ?_⟩
        rw [hflip (k.val - 1) (by omega) (by omega)]
        have hfin : (⟨k.val - 1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
        rw [hfin]
        have hval1 := hvals ⟨k.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hval2 := hvals k hL (le_of_lt hR)
        have hval3 := hvals ⟨k.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hne1 := halt (k.val - 1) (by omega) (by omega)
        rw [hfin] at hne1
        omega
    · ext; dsimp only [j]; split_ifs <;> omega

lemma swSwapColor_spec {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (c : ℕ) {κ : Fin n → ℕ} (hκ : ProperColoring G κ) :
    let κ' := swSwapColor G c κ
    ProperColoring G κ' ∧
    coloringContent κ' = (coloringContent κ).mapDomain (Equiv.swap c (c + 1)) ∧
    coInvCountColor G κ' = coInvCountColor G κ ∧
    swSwapColor G c κ' = κ := by
  intro κ'
  set V := twoColorSet c κ
  set enum : Fin V.card ↪o Fin n := V.orderEmbOfFin rfl
  have henum_mem : ∀ i : Fin V.card, enum i ∈ V := fun i => Finset.orderEmbOfFin_mem V rfl i
  have hκ'_at : ∀ i : Fin V.card,
      κ' (enum i) =
        if (pathCompRight G enum i - pathCompLeft G enum i + 1) % 2 = 1 then
          Equiv.swap c (c + 1) (κ (enum i))
        else κ (enum i) := by
    intro i
    dsimp only [κ', swSwapColor]
    rw [dite_eq_left (henum_mem i)]
    have hrange : enum i ∈ Set.range enum := by
      rw [Finset.range_orderEmbOfFin]; exact henum_mem i
    have hi_eq : Classical.choose hrange = i :=
      enum.injective (Classical.choose_spec hrange)
    rw [hi_eq]
  have hκ'_out : ∀ v : Fin n, v ∉ V → κ' v = κ v := fun v hv => by
    dsimp only [κ', swSwapColor]
    rw [dite_eq_right hv]
  have hV_eq : twoColorSet c κ' = V := by
    ext v
    simp only [V, twoColorSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ V
    · have hrange : v ∈ Set.range enum := by rw [Finset.range_orderEmbOfFin]; exact hv
      rcases hrange with ⟨i, rfl⟩
      rw [hκ'_at i]
      have hvi : κ (enum i) = c ∨ κ (enum i) = c + 1 := (Finset.mem_filter.mp hv).2
      split_ifs
      · rcases hvi with h | h <;> simp [h]
      · simp [hvi]
    · rw [hκ'_out v hv]
  have hκ'_in_pair : ∀ v ∈ V, κ' v = c ∨ κ' v = c + 1 := fun v hv => by
    have hv' : v ∈ twoColorSet c κ' := hV_eq.symm ▸ hv
    exact (Finset.mem_filter.mp hv').2
  have hprop : ProperColoring G κ' := by
    intro u v hadj
    by_cases hu : u ∈ V <;> by_cases hv : v ∈ V
    · rcases (show u ∈ Set.range enum by rw [Finset.range_orderEmbOfFin]; exact hu) with ⟨iu, rfl⟩
      rcases (show v ∈ Set.range enum by rw [Finset.range_orderEmbOfFin]; exact hv) with ⟨iv, rfl⟩
      have hne_i : iu ≠ iv := fun h => G.loopless.irrefl _ (h ▸ hadj)
      have hsame_comp : pathCompLeft G enum iu = pathCompLeft G enum iv ∧
          pathCompRight G enum iu = pathCompRight G enum iv := by
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · have hadj_next : iv.val = iu.val + 1 := by
            by_contra hne
            have hmid : iu.val + 1 < iv.val := by omega
            have h1 : enum iu < enum ⟨iu.val + 1, by omega⟩ := enum.strictMono (by simp [Fin.lt_def])
            have h2 : enum ⟨iu.val + 1, by omega⟩ < enum iv := enum.strictMono hmid
            exact dyck_twoColor_no_jump hG c hκ hu (henum_mem _) hv h1 h2 hadj
          have hlt_R : iu.val < pathCompRight G enum iu := by
            by_contra hge
            have heq_R : pathCompRight G enum iu = iu.val := le_antisymm (not_lt.mp hge) (le_pathCompRight G enum iu)
            have hlt_m : pathCompRight G enum iu + 1 < V.card := by omega
            have hnadj := pathCompRight_boundary G enum iu hlt_m
            have hfin1 : (⟨pathCompRight G enum iu, pathCompRight_lt G enum iu⟩ : Fin V.card) = iu := Fin.ext heq_R
            have hfin2 : (⟨pathCompRight G enum iu + 1, hlt_m⟩ : Fin V.card) = iv := Fin.ext (by dsimp only; omega)
            rw [hfin1, hfin2] at hnadj
            exact hnadj hadj
          have hmem_iv := pathComp_eq_of_mem G enum iu iv
            (le_trans (pathCompLeft_le G enum iu) (le_of_lt hlt)) (by omega)
          exact ⟨hmem_iv.1.symm, hmem_iv.2.symm⟩
        · have hadj' := G.symm.symm _ _ hadj
          have hadj_next : iu.val = iv.val + 1 := by
            by_contra hne
            have hmid : iv.val + 1 < iu.val := by omega
            have h1 : enum iv < enum ⟨iv.val + 1, by omega⟩ := enum.strictMono (by simp [Fin.lt_def])
            have h2 : enum ⟨iv.val + 1, by omega⟩ < enum iu := enum.strictMono hmid
            exact dyck_twoColor_no_jump hG c hκ hv (henum_mem _) hu h1 h2 hadj'
          have hlt_R : iv.val < pathCompRight G enum iv := by
            by_contra hge
            have heq_R : pathCompRight G enum iv = iv.val := le_antisymm (not_lt.mp hge) (le_pathCompRight G enum iv)
            have hlt_m : pathCompRight G enum iv + 1 < V.card := by omega
            have hnadj := pathCompRight_boundary G enum iv hlt_m
            have hfin1 : (⟨pathCompRight G enum iv, pathCompRight_lt G enum iv⟩ : Fin V.card) = iv := Fin.ext heq_R
            have hfin2 : (⟨pathCompRight G enum iv + 1, hlt_m⟩ : Fin V.card) = iu := Fin.ext (by dsimp only; omega)
            rw [hfin1, hfin2] at hnadj
            exact hnadj hadj'
          exact pathComp_eq_of_mem G enum iv iu
            (le_trans (pathCompLeft_le G enum iv) (le_of_lt hgt)) (by omega)
      rw [hκ'_at iu, hκ'_at iv, hsame_comp.1, hsame_comp.2]
      split_ifs
      · exact fun h => hκ _ _ hadj ((Equiv.swap c (c + 1)).injective h)
      · exact hκ _ _ hadj
    · rw [hκ'_out v hv]
      have h1 := hκ'_in_pair u hu
      have h2 : ¬ (κ v = c ∨ κ v = c + 1) := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      omega
    · rw [hκ'_out u hu]
      have h1 := hκ'_in_pair v hv
      have h2 : ¬ (κ u = c ∨ κ u = c + 1) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      omega
    · rw [hκ'_out u hu, hκ'_out v hv]
      exact hκ u v hadj
  -- Component starts in `Fin V.card` partition `Fin V.card` into disjoint intervals `[L, R]`.
  let compStarts : Finset (Fin V.card) :=
    Finset.univ.filter (fun i : Fin V.card => pathCompLeft G enum i = i.val)
  have hstart_of : ∀ i : Fin V.card,
      (⟨pathCompLeft G enum i, lt_of_le_of_lt (pathCompLeft_le G enum i) i.isLt⟩ : Fin V.card) ∈ compStarts := by
    intro i
    simp only [compStarts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (pathComp_eq_of_mem G enum i ⟨pathCompLeft G enum i, _⟩ le_rfl
      (le_trans (pathCompLeft_le G enum i) (le_pathCompRight G enum i))).1
  have hcomp_fiber : ∀ s ∈ compStarts, ∀ i : Fin V.card,
      (⟨pathCompLeft G enum i, lt_of_le_of_lt (pathCompLeft_le G enum i) i.isLt⟩ : Fin V.card) = s ↔
        s.val ≤ i.val ∧ i.val ≤ pathCompRight G enum s := by
    intro s hs i
    have hsL : pathCompLeft G enum s = s.val := (Finset.mem_filter.mp hs).2
    constructor
    · intro heq
      have hL : pathCompLeft G enum i = s.val := congrArg Fin.val heq
      have hLi : pathCompLeft G enum i ≤ i.val := pathCompLeft_le G enum i
      have hs_eq := pathComp_eq_of_mem G enum i s (by omega)
        (le_trans (by omega : s.val ≤ i.val) (le_pathCompRight G enum i))
      exact ⟨by omega, by rw [hs_eq.2]; exact le_pathCompRight G enum i⟩
    · rintro ⟨h1, h2⟩
      have hi_eq := pathComp_eq_of_mem G enum s i (hsL.symm ▸ h1) h2
      exact Fin.ext (hi_eq.1.trans hsL)
  have hcont : coloringContent κ' = (coloringContent κ).mapDomain (Equiv.swap c (c + 1)) := by
    ext x
    rw [coloringContent_apply, Finsupp.mapDomain_equiv_apply, coloringContent_apply]
    by_cases hx : x = c ∨ x = c + 1
    · -- Both sides count vertices in `V`, decompose over `Fin V.card` via `enum`, then by `compStarts`.
      have hcnt_V : ∀ (f : Fin n → ℕ) (a : ℕ), (a = c ∨ a = c + 1) →
          (∀ v, v ∈ V ↔ f v = c ∨ f v = c + 1) →
          (Finset.univ.filter (fun v : Fin n => f v = a)).card =
            (Finset.univ.filter (fun i : Fin V.card => f (enum i) = a)).card := by
        intro f a ha hfV
        symm
        refine Finset.card_bij (fun i _ => enum i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i1 _ i2 _ h; exact enum.injective h
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hvV : v ∈ V := (hfV v).mpr (by rcases ha with rfl | rfl <;> simp [hv])
          rcases (show v ∈ Set.range enum by rw [Finset.range_orderEmbOfFin]; exact hvV) with ⟨i, rfl⟩
          exact ⟨i, by simp [hv], rfl⟩
      have hswap_in : (Equiv.swap c (c + 1)).symm x = c ∨ (Equiv.swap c (c + 1)).symm x = c + 1 := by
        rcases hx with rfl | rfl <;> simp
      rw [hcnt_V κ' x hx (fun v => by
            have := Finset.ext_iff.mp hV_eq v
            simpa [twoColorSet] using this.symm),
          hcnt_V κ _ hswap_in (fun v => by simp [V, twoColorSet])]
      rw [Finset.card_eq_sum_card_fiberwise
            (f := fun i : Fin V.card => (⟨pathCompLeft G enum i, lt_of_le_of_lt (pathCompLeft_le G enum i) i.isLt⟩ : Fin V.card))
            (t := compStarts) (fun i _ => hstart_of i),
          Finset.card_eq_sum_card_fiberwise
            (f := fun i : Fin V.card => (⟨pathCompLeft G enum i, lt_of_le_of_lt (pathCompLeft_le G enum i) i.isLt⟩ : Fin V.card))
            (t := compStarts) (fun i _ => hstart_of i)]
      apply Finset.sum_congr rfl
      intro s hs
      have hsL : pathCompLeft G enum s = s.val := (Finset.mem_filter.mp hs).2
      have hsR : pathCompRight G enum s < V.card := pathCompRight_lt G enum s
      have hs_le : s.val ≤ pathCompRight G enum s := le_pathCompRight G enum s
      have hfilt_eq : ∀ (P : Fin V.card → Prop) [DecidablePred P],
          ((Finset.univ.filter P).filter (fun i : Fin V.card =>
            (⟨pathCompLeft G enum i, lt_of_le_of_lt (pathCompLeft_le G enum i) i.isLt⟩ : Fin V.card) = s)) =
          Finset.univ.filter (fun i : Fin V.card =>
            s.val ≤ i.val ∧ i.val ≤ pathCompRight G enum s ∧ P i) := by
        intro P _; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcomp_fiber s hs i]
        tauto
      rw [hfilt_eq, hfilt_eq]
      by_cases hodd : (pathCompRight G enum s - s.val + 1) % 2 = 1
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, hcol⟩
          refine ⟨h1, h2, ?_⟩
          have hi_eq := pathComp_eq_of_mem G enum s i (hsL.symm ▸ h1) h2
          rw [hκ'_at i, hi_eq.1, hi_eq.2, hsL, ite_eq_left hodd] at hcol
          have hsw := congrArg (Equiv.swap c (c + 1)).symm hcol
          simpa using hsw
        · rintro ⟨h1, h2, hcol⟩
          refine ⟨h1, h2, ?_⟩
          have hi_eq := pathComp_eq_of_mem G enum s i (hsL.symm ▸ h1) h2
          rw [hκ'_at i, hi_eq.1, hi_eq.2, hsL, ite_eq_left hodd, hcol, Equiv.apply_symm_apply]
      · have heven : (pathCompRight G enum s - s.val + 1) % 2 = 0 := by omega
        have hfix : Finset.univ.filter (fun i : Fin V.card =>
              s.val ≤ i.val ∧ i.val ≤ pathCompRight G enum s ∧ κ' (enum i) = x) =
            Finset.univ.filter (fun i : Fin V.card =>
              s.val ≤ i.val ∧ i.val ≤ pathCompRight G enum s ∧ κ (enum i) = x) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨h1, h2, hcol⟩ <;> refine ⟨h1, h2, ?_⟩
          · have hi_eq := pathComp_eq_of_mem G enum s i (hsL.symm ▸ h1) h2
            rwa [hκ'_at i, hi_eq.1, hi_eq.2, hsL, ite_eq_right hodd] at hcol
          · have hi_eq := pathComp_eq_of_mem G enum s i (hsL.symm ▸ h1) h2
            rwa [hκ'_at i, hi_eq.1, hi_eq.2, hsL, ite_eq_right hodd]
        rw [hfix]
        have hbal := alternating_interval_even_counts c (fun i => κ (enum i)) s.val (pathCompRight G enum s)
          hs_le hsR
          (fun j _ _ => (Finset.mem_filter.mp (henum_mem j)).2)
          (fun j hj1 hj2 => hκ _ _ (pathComp_adj_inside G enum s (hsL.symm ▸ hj1) hj2))
          heven
        rcases hx with rfl | rfl
        · simpa using hbal
        · simpa using hbal.symm
    · have hne1 : x ≠ c := fun h => hx (Or.inl h)
      have hne2 : x ≠ c + 1 := fun h => hx (Or.inr h)
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hv : v ∈ V
      · have h1 := hκ'_in_pair v hv
        have h2 := (Finset.mem_filter.mp hv).2
        omega
      · rw [hκ'_out v hv]
  have hcoinv : coInvCountColor G κ' = coInvCountColor G κ := by
    unfold coInvCountColor
    -- Split `coInvSetColor` into edges with both endpoints in `V` vs at least one endpoint outside `V`.
    have hsplit : ∀ (f : Fin n → ℕ),
        (coInvSetColor G f).card =
          ((coInvSetColor G f).filter (fun p => p.1 ∈ V ∧ p.2 ∈ V)).card +
          ((coInvSetColor G f).filter (fun p => ¬ (p.1 ∈ V ∧ p.2 ∈ V))).card := fun f =>
      (Finset.card_filter_add_card_filter_not _).symm
    rw [hsplit κ', hsplit κ]
    congr 1
    · -- Edges with both endpoints in `V` are consecutive edges `(enum j, enum (j+1))` inside components!
      have hedge_bij : ∀ (f : Fin n → ℕ),
          ((coInvSetColor G f).filter (fun p => p.1 ∈ V ∧ p.2 ∈ V)).card =
          ∑ s ∈ compStarts,
            (Finset.univ.filter (fun j : Fin V.card =>
              s.val ≤ j.val ∧ ∃ hj : j.val < pathCompRight G enum s,
                f (enum j) < f (enum ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) (pathCompRight_lt G enum s)⟩))).card := by
        intro f
        have h1 : ((coInvSetColor G f).filter (fun p => p.1 ∈ V ∧ p.2 ∈ V)).card =
            (Finset.univ.filter (fun j : Fin V.card =>
              ∃ hj : j.val + 1 < V.card,
                G.Adj (enum j) (enum ⟨j.val + 1, hj⟩) ∧ f (enum j) < f (enum ⟨j.val + 1, hj⟩))).card := by
          symm
          refine Finset.card_bij
            (fun j hj => (enum j, enum ⟨j.val + 1, (Finset.mem_filter.mp hj).2.choose⟩)) ?_ ?_ ?_
          · intro j hj
            have h2 := (Finset.mem_filter.mp hj).2
            rcases h2 with ⟨hjlt, hadj, hlt⟩
            simp only [Finset.mem_filter, coInvSetColor, mem_edgeSet]
            exact ⟨⟨⟨enum.strictMono (by simp [Fin.lt_def]), hadj⟩, hlt⟩, henum_mem j, henum_mem _⟩
          · intro j1 _ j2 _ heq
            exact enum.injective (congrArg Prod.fst heq)
          · intro ⟨u, v⟩ huv
            simp only [Finset.mem_filter, coInvSetColor, mem_edgeSet] at huv
            rcases huv with ⟨⟨⟨hlt_uv, hadj⟩, hlt_f⟩, hu, hv⟩
            rcases (show u ∈ Set.range enum by rw [Finset.range_orderEmbOfFin]; exact hu) with ⟨iu, rfl⟩
            rcases (show v ∈ Set.range enum by rw [Finset.range_orderEmbOfFin]; exact hv) with ⟨iv, rfl⟩
            have hlt_i : iu < iv := enum.lt_iff_lt.mp hlt_uv
            have hconsec : iv.val = iu.val + 1 := by
              by_contra hne
              have hmid : iu.val + 1 < iv.val := by omega
              exact dyck_twoColor_no_jump hG c hκ hu (henum_mem ⟨iu.val + 1, by omega⟩) hv
                (enum.strictMono (by simp [Fin.lt_def])) (enum.strictMono hmid) hadj
            have hiult : iu.val + 1 < V.card := hconsec ▸ iv.isLt
            have hiv_eq : (⟨iu.val + 1, hiult⟩ : Fin V.card) = iv := Fin.ext hconsec.symm
            refine ⟨iu, ?_, Prod.ext rfl (congrArg enum hiv_eq)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hiult, hiv_eq.symm ▸ hadj, hiv_eq.symm ▸ hlt_f⟩
        rw [h1, Finset.card_eq_sum_card_fiberwise
          (f := fun j : Fin V.card => (⟨pathCompLeft G enum j, lt_of_le_of_lt (pathCompLeft_le G enum j) j.isLt⟩ : Fin V.card))
          (t := compStarts) (fun j _ => hstart_of j)]
        apply Finset.sum_congr rfl
        intro s hs
        have hsL : pathCompLeft G enum s = s.val := (Finset.mem_filter.mp hs).2
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcomp_fiber s hs j]
        constructor
        · rintro ⟨⟨hjlt, hadj, hlt⟩, h1, h2⟩
          have hj_ltR : j.val < pathCompRight G enum s := by
            by_contra hge
            have heq : j.val = pathCompRight G enum s := by omega
            have hfin1 : (⟨pathCompRight G enum s, pathCompRight_lt G enum s⟩ : Fin V.card) = j := Fin.ext heq.symm
            have hfin2 : (⟨pathCompRight G enum s + 1, by omega⟩ : Fin V.card) = ⟨j.val + 1, hjlt⟩ :=
              Fin.ext (by dsimp only; omega)
            have hnadj := pathCompRight_boundary G enum s (by omega)
            rw [hfin1, hfin2] at hnadj
            exact hnadj hadj
          exact ⟨h1, hj_ltR, hlt⟩
        · rintro ⟨h1, hj_ltR, hlt⟩
          have hjlt : j.val + 1 < V.card := lt_of_le_of_lt (Nat.succ_le_of_lt hj_ltR) (pathCompRight_lt G enum s)
          exact ⟨⟨hjlt, pathComp_adj_inside G enum s (hsL.symm ▸ h1) hj_ltR, hlt⟩, h1, le_of_lt hj_ltR⟩
      rw [hedge_bij κ', hedge_bij κ]
      apply Finset.sum_congr rfl
      intro s hs
      have hsL : pathCompLeft G enum s = s.val := (Finset.mem_filter.mp hs).2
      have hsR : pathCompRight G enum s < V.card := pathCompRight_lt G enum s
      have hs_le : s.val ≤ pathCompRight G enum s := le_pathCompRight G enum s
      by_cases hodd : (pathCompRight G enum s - s.val + 1) % 2 = 1
      · have heq_set :
            Finset.univ.filter (fun j : Fin V.card =>
              s.val ≤ j.val ∧ ∃ hj : j.val < pathCompRight G enum s,
                κ' (enum j) < κ' (enum ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) hsR⟩)) =
            Finset.univ.filter (fun j : Fin V.card =>
              s.val ≤ j.val ∧ ∃ hj : j.val < pathCompRight G enum s,
                Equiv.swap c (c + 1) (κ (enum j)) <
                  Equiv.swap c (c + 1) (κ (enum ⟨j.val + 1, by omega⟩))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨h1, h2, hlt⟩ <;> refine ⟨h1, h2, ?_⟩
          · have hj1 := pathComp_eq_of_mem G enum s j (hsL.symm ▸ h1) (le_of_lt h2)
            have hj2 := pathComp_eq_of_mem G enum s ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (Nat.succ_le_of_lt h2)
            rwa [hκ'_at j, hκ'_at ⟨j.val + 1, _⟩, hj1.1, hj1.2, hj2.1, hj2.2, hsL, ite_eq_left hodd, ite_eq_left hodd] at hlt
          · have hj1 := pathComp_eq_of_mem G enum s j (hsL.symm ▸ h1) (le_of_lt h2)
            have hj2 := pathComp_eq_of_mem G enum s ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (Nat.succ_le_of_lt h2)
            rwa [hκ'_at j, hκ'_at ⟨j.val + 1, _⟩, hj1.1, hj1.2, hj2.1, hj2.2, hsL, ite_eq_left hodd, ite_eq_left hodd]
        rw [heq_set]
        exact alternating_interval_odd_coinv c (fun i => κ (enum i)) s.val (pathCompRight G enum s)
          hs_le hsR
          (fun j _ _ => (Finset.mem_filter.mp (henum_mem j)).2)
          (fun j hj1 hj2 => hκ _ _ (pathComp_adj_inside G enum s (hsL.symm ▸ hj1) hj2))
          hodd
      · congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨h1, h2, hlt⟩ <;> refine ⟨h1, h2, ?_⟩
        · have hj1 := pathComp_eq_of_mem G enum s j (hsL.symm ▸ h1) (le_of_lt h2)
          have hj2 := pathComp_eq_of_mem G enum s ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (Nat.succ_le_of_lt h2)
          rwa [hκ'_at j, hκ'_at ⟨j.val + 1, _⟩, hj1.1, hj1.2, hj2.1, hj2.2, hsL, ite_eq_right hodd, ite_eq_right hodd] at hlt
        · have hj1 := pathComp_eq_of_mem G enum s j (hsL.symm ▸ h1) (le_of_lt h2)
          have hj2 := pathComp_eq_of_mem G enum s ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (Nat.succ_le_of_lt h2)
          rwa [hκ'_at j, hκ'_at ⟨j.val + 1, _⟩, hj1.1, hj1.2, hj2.1, hj2.2, hsL, ite_eq_right hodd, ite_eq_right hodd]
    · -- Edges with at least one endpoint outside `V` have identical relative order!
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_filter, coInvSetColor, mem_edgeSet]
      have hcmp : ¬ (u ∈ V ∧ v ∈ V) → (κ' u < κ' v ↔ κ u < κ v) := by
        intro hnot
        by_cases hu : u ∈ V
        · have hv : v ∉ V := fun hv => hnot ⟨hu, hv⟩
          rw [hκ'_out v hv]
          have h1 := hκ'_in_pair u hu
          have h2 := (Finset.mem_filter.mp hu).2
          have h3 : ¬ (κ v = c ∨ κ v = c + 1) := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          omega
        · rw [hκ'_out u hu]
          by_cases hv : v ∈ V
          · have h1 := hκ'_in_pair v hv
            have h2 := (Finset.mem_filter.mp hv).2
            have h3 : ¬ (κ u = c ∨ κ u = c + 1) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
            omega
          · rw [hκ'_out v hv]
      tauto
  have hinv : swSwapColor G c κ' = κ := by
    funext v
    by_cases hv : v ∈ V
    · have hrange : v ∈ Set.range enum := by rw [Finset.range_orderEmbOfFin]; exact hv
      rcases hrange with ⟨i, rfl⟩
      have hv' : enum i ∈ twoColorSet c κ' := hV_eq.symm ▸ hv
      -- Since `twoColorSet c κ' = V`, the order embedding is identical up to cast.
      have hcast : ∀ (W : Finset (Fin n)) (hW : W = V),
          (if hw : enum i ∈ W then
            let j : Fin W.card := Classical.choose (show enum i ∈ Set.range (W.orderEmbOfFin rfl) by
              rw [Finset.range_orderEmbOfFin]; exact hw)
            if (pathCompRight G (W.orderEmbOfFin rfl) j - pathCompLeft G (W.orderEmbOfFin rfl) j + 1) % 2 = 1 then
              Equiv.swap c (c + 1) (κ' (enum i))
            else κ' (enum i)
          else κ' (enum i)) = κ (enum i) := by
        rintro _ rfl
        rw [dite_eq_left hv]
        have hrange' : enum i ∈ Set.range enum := by rw [Finset.range_orderEmbOfFin]; exact hv
        have hj_eq : Classical.choose hrange' = i :=
          enum.injective (Classical.choose_spec hrange')
        rw [hj_eq, hκ'_at i]
        by_cases hodd : (pathCompRight G enum i - pathCompLeft G enum i + 1) % 2 = 1
        · change (if (pathCompRight G enum i - pathCompLeft G enum i + 1) % 2 = 1 then
              Equiv.swap c (c + 1) _ else _) = κ (enum i)
          simp [hodd]
        · change (if (pathCompRight G enum i - pathCompLeft G enum i + 1) % 2 = 1 then
              Equiv.swap c (c + 1) _ else _) = κ (enum i)
          simp [hodd]
      exact hcast (twoColorSet c κ') hV_eq
    · have hv' : v ∉ twoColorSet c κ' := fun h => hv (hV_eq ▸ h)
      simp only [swSwapColor, dite_eq_right hv']
      exact hκ'_out v hv
  exact ⟨hprop, hcont, hcoinv, hinv⟩

/-- **Shareshian-Wachs Theorem 4.5** (proved completely from first principles):
for every Dyck graph `G`, the chromatic quasisymmetric function `χ_G[X; q]` is symmetric! -/
theorem chiG_isSym_of_dyck {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) : IsSym n (chiG G) := by
  refine ⟨fun e hne => ?_, fun π e => ?_⟩
  · rw [coeff_chiG]
    suffices hemp : (coloringsWithContent n e).filter (fun f => ProperColoring G (liftColor f)) = ∅ by
      simp [hemp]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have hcont : coloringContent (liftColor f) = e :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    exact hne (hcont ▸ compOfMonomial_coloringContent_sum (liftColor f))
  · refine coeff_mapDomain_eq_of_adj_swap (fun c e' => ?_) π e
    rw [coeff_chiG, coeff_chiG]
    symm
    refine Finset.sum_bij
      (fun f hf =>
        let κ' := swSwapColor G c (liftColor f)
        have hf' := Finset.mem_filter.mp hf
        have hcont_f : coloringContent (liftColor f) = e' := (Finset.mem_filter.mp hf'.1).2
        have hsp := swSwapColor_spec hG c hf'.2
        fun i : Fin n => ⟨κ' i, by
          have hm := mem_support_coloringContent κ' i
          rwa [hsp.2.1, hcont_f] at hm⟩)
      ?_ ?_ ?_ ?_
    · intro f hf
      simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hsp := swSwapColor_spec hG c hf.2
      exact ⟨hsp.2.1.trans (congrArg _ hf.1), hsp.1⟩
    · intro f1 hf1 f2 hf2 heq
      simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      have hsp1 := swSwapColor_spec hG c hf1.2
      have hsp2 := swSwapColor_spec hG c hf2.2
      have hκeq : swSwapColor G c (liftColor f1) = swSwapColor G c (liftColor f2) := by
        funext i; exact congrArg Subtype.val (congrFun heq i)
      have hlf : liftColor f1 = liftColor f2 := by
        rw [← hsp1.2.2.2, ← hsp2.2.2.2, hκeq]
      funext i; exact Subtype.ext (congrFun hlf i)
    · intro g hg
      simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have hsp := swSwapColor_spec hG c hg.2
      have hcont_back : coloringContent (swSwapColor G c (liftColor g)) = e' := by
        rw [hsp.2.1, hg.1]
        ext x; rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
        simp
      let f : Fin n → e'.support := fun i =>
        ⟨swSwapColor G c (liftColor g) i,
          Eq.mp (congrArg (fun s : Finset ℕ => swSwapColor G c (liftColor g) i ∈ s)
            (congrArg Finsupp.support hcont_back)) (mem_support_coloringContent _ i)⟩
      refine ⟨f, ?_, ?_⟩
      · simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcont_back, hsp.1⟩
      · funext i; exact Subtype.ext (congrFun hsp.2.2.2 i)
    · intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      have hsp := swSwapColor_spec hG c hf'
      exact congrArg (fun k => (Polynomial.X : Polynomial ℚ) ^ k) hsp.2.2.1.symm

/-! ## Theorem 3 (Conjecture 11.3, Proof 1) and Athanasiadis's Power-Sum Formula -/

/-- **Theorem 3 (Proof 1 of Conjecture 11.3, general form)**:
if `G = Inc(P)` is a naturally labelled co-comparability graph (`n ≥ 1`) whose chromatic
quasisymmetric function `χ_G[X; q]` is symmetric, then `N_{G, α}(q) = N_{G, λ(α)}(q)` in `ℤ[q]`
for every composition `α ⊨ n`. -/
theorem conj_11_3_from_sym {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) (hsym : IsSym n (chiG G)) (α : Composition n) :
    NPoly G α = NPoly G α.lambdaOf := by
  apply NPoly_eq_of_NPolyQ_eq
  obtain ⟨d, hd⟩ := omegaQSym_isSym hn hsym
  have h1 := conj_11_1_cocomp hn hG
  rw [hd] at h1
  have hp_expand :
      ∑ lam : Partition n, d lam • p_basis (Polynomial ℚ) lam =
      ∑ γ : Composition n, d γ.toPartition • Psi_basis (Polynomial ℚ) γ := by
    simp_rw [p_eq_sum_Psi (Polynomial ℚ), Finset.smul_sum]
    have hstep :
        ∑ lam : Partition n,
          ∑ γ ∈ Finset.univ.filter (fun γ : Composition n => γ.toPartition = lam),
            d lam • Psi_basis (Polynomial ℚ) γ =
        ∑ lam : Partition n, ∑ γ : Composition n,
          (if γ.toPartition = lam then d lam else 0) • Psi_basis (Polynomial ℚ) γ := by
      apply Finset.sum_congr rfl
      intro lam _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro γ _; split_ifs <;> simp
    rw [hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro γ _
    rw [Finset.sum_eq_single γ.toPartition]
    · simp
    · intro lam _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hp_expand] at h1
  have hcoeff := Psi_sum_ext_iff.mp h1
  have hα := hcoeff α
  have hlam := hcoeff α.lambdaOf
  have hpart_eq : α.lambdaOf.toPartition = α.toPartition := Partition.ext α.lambdaOf_idem
  rw [hpart_eq, α.zComp_lambdaOf] at hlam
  have heq_mul : algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α =
      algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α.lambdaOf :=
    hα.symm.trans hlam
  have hz_ne : (α.zComp : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt α.zComp_pos)
  have hinv_ne : algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) ≠ 0 := by
    intro h0
    have h1' := congrArg (fun p : Polynomial ℚ => p * algebraMap ℚ (Polynomial ℚ) (α.zComp : ℚ)) h0
    rw [zero_mul, ← map_mul, one_div_mul_cancel hz_ne, map_one] at h1'
    exact one_ne_zero h1'
  exact mul_left_cancel₀ hinv_ne heq_mul

/-- **Theorem 3 (Proof 1 of Conjecture 11.3 on all Dyck graphs)**:
for every Dyck graph `G` (`n ≥ 1`) and every composition `α ⊨ n`,
`N_{G, α}(q) = N_{G, λ(α)}(q)` in `ℤ[q]`. -/
theorem conj_11_3_dyck_proof1 {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : Composition n) :
    NPoly G α = NPoly G α.lambdaOf :=
  conj_11_3_from_sym hn hG.toCoComp (chiG_isSym_of_dyck hG) α

/-- **Athanasiadis's power-sum formula (Eq. (1.1))**, recovered directly from Conjecture 11.1 +
Conjecture 11.3 without Schur expansions:
`ω χ_G[X; q] = ∑_{λ ⊢ n} (N_{G, λ}(q) / z_λ) p_λ`. -/
theorem athanasiadis_power_sum_formula {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ lam : Partition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (lam.toComp.zComp : ℚ)) * NPolyQ G lam.toComp) •
          p_basis (Polynomial ℚ) lam := by
  rw [conj_11_1_cocomp hn hG.toCoComp]
  symm
  simp_rw [p_eq_sum_Psi (Polynomial ℚ), Finset.smul_sum]
  have h1 :
      ∑ lam : Partition n,
        ∑ α ∈ Finset.univ.filter (fun α : Composition n => α.toPartition = lam),
          (algebraMap ℚ (Polynomial ℚ) (1 / (lam.toComp.zComp : ℚ)) * NPolyQ G lam.toComp) •
            Psi_basis (Polynomial ℚ) α =
      ∑ lam : Partition n, ∑ α : Composition n,
        (if α.toPartition = lam then
          algebraMap ℚ (Polynomial ℚ) (1 / (lam.toComp.zComp : ℚ)) * NPolyQ G lam.toComp
        else 0) • Psi_basis (Polynomial ℚ) α := by
    apply Finset.sum_congr rfl
    intro lam _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro α _; split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_eq_single α.toPartition]
  · rw [ite_eq_left rfl]
    congr 1
    have hN : NPolyQ G α.toPartition.toComp = NPolyQ G α := by
      have hZ := (conj_11_3_dyck_proof1 hn hG α).symm
      change NPolyQ G α.lambdaOf = NPolyQ G α
      rw [NPolyQ_eq_map, NPolyQ_eq_map, hZ]
    rw [hN, show α.toPartition.toComp.zComp = α.zComp from α.zComp_lambdaOf]
  · intro lam _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Flip Invariance of `χ_G[X; q]` and Single-Block Flip Identity for Dyck Graphs -/

/-- Reversal permutation of `{0, ..., M - 1}` inside `ℕ` (fixing `c ≥ M`). -/
def revColorPerm (M : ℕ) : Equiv.Perm ℕ where
  toFun c := if c < M then M - 1 - c else c
  invFun c := if c < M then M - 1 - c else c
  left_inv c := by
    by_cases hc : c < M
    · have h1 : M - 1 - c < M := by omega
      simp only [hc, ite_true, h1]; omega
    · simp [hc]
  right_inv c := by
    by_cases hc : c < M
    · have h1 : M - 1 - c < M := by omega
      simp only [hc, ite_true, h1]; omega
    · simp [hc]

/-- For every Dyck graph `G`, `χ_{G^flip}[X; q] = χ_G[X; q]`. -/
theorem chiG_flip_eq_of_dyck {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) : chiG (graphFlip G) = chiG G := by
  refine MvPowerSeries.ext fun e => ?_
  let M : ℕ := e.support.sup id + 1
  have hltM : ∀ c ∈ e.support, c < M := fun c hc =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hc)
  have hsym := (chiG_isSym_of_dyck hG).2 (revColorPerm M) e
  rw [← hsym, coeff_chiG, coeff_chiG]
  refine Finset.sum_bij
    (fun f _ =>
      fun v : Fin n =>
        ⟨revColorPerm M (f (Fin.rev v)).val, by
          have hm := (f (Fin.rev v)).2
          rw [Finsupp.mem_support_iff, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
          exact Finsupp.mem_support_iff.mp hm⟩)
    ?_ ?_ ?_ ?_
  · intro f hf
    simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    refine ⟨?_, ?_⟩
    · have h1 : ∀ (hpf : ∀ v : Fin n, revColorPerm M (f (Fin.rev v)).val ∈ (e.mapDomain (revColorPerm M)).support),
          liftColor (fun v : Fin n => (⟨revColorPerm M (f (Fin.rev v)).val, hpf v⟩ : (e.mapDomain (revColorPerm M)).support)) =
            (revColorPerm M) ∘ (liftColor f ∘ Fin.revPerm) := fun _ => rfl
      rw [h1, ← coloringContent_mapDomain, coloringContent_comp_perm, hf.1]
    · intro u v hadj
      have hadj' : (graphFlip G).Adj (Fin.rev u) (Fin.rev v) := by
        simp [graphFlip, hadj]
      have hne := hf.2 (Fin.rev u) (Fin.rev v) hadj'
      exact fun h => hne ((revColorPerm M).injective h)
  · intro f1 _ f2 _ heq
    funext v
    apply Subtype.ext
    have h1 := congrArg Subtype.val (congrFun heq (Fin.rev v))
    simp only [Fin.rev_rev] at h1
    exact (revColorPerm M).injective h1
  · intro g hg
    simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    let f : Fin n → e.support := fun v =>
      ⟨(revColorPerm M).symm (g (Fin.rev v)).val, by
        have hm := (g (Fin.rev v)).2
        rw [Finsupp.mem_support_iff, Finsupp.mapDomain_equiv_apply] at hm
        exact Finsupp.mem_support_iff.mpr hm⟩
    refine ⟨f, ?_, ?_⟩
    · simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have h1 : liftColor f = (revColorPerm M).symm ∘ (liftColor g ∘ Fin.revPerm) := rfl
        rw [h1, ← coloringContent_mapDomain, coloringContent_comp_perm, hg.1]
        ext x; rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]; simp
      · intro u v hadj
        have hadj' : G.Adj (Fin.rev u) (Fin.rev v) := hadj
        have hne := hg.2 (Fin.rev u) (Fin.rev v) hadj'
        exact fun h => hne ((revColorPerm M).symm.injective h)
    · funext v; apply Subtype.ext; simp [f]
  · intro f _
    congr 1
    unfold coInvCountColor
    refine Finset.card_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ huv
      simp only [coInvSetColor, Finset.mem_filter, mem_edgeSet] at huv ⊢
      rcases huv with ⟨⟨huv_lt, hadj⟩, hcol_lt⟩
      have hfu_lt : (f u).val < M := hltM _ (f u).2
      have hfv_lt : (f v).val < M := hltM _ (f v).2
      refine ⟨⟨Fin.rev_lt_rev.mpr huv_lt, G.symm.symm _ _ hadj⟩, ?_⟩
      change revColorPerm M (f (Fin.rev (Fin.rev v))).val < revColorPerm M (f (Fin.rev (Fin.rev u))).val
      change (f u).val < (f v).val at hcol_lt
      simp only [Fin.rev_rev, revColorPerm, Equiv.coe_fn_mk, ite_eq_left hfu_lt, ite_eq_left hfv_lt]
      omega
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.rev_injective heq.2) (Fin.rev_injective heq.1)
    · intro ⟨u, v⟩ huv
      simp only [coInvSetColor, Finset.mem_filter, mem_edgeSet] at huv
      rcases huv with ⟨⟨huv_lt, hadj⟩, hcol_lt⟩
      refine ⟨(Fin.rev v, Fin.rev u), ?_, by simp⟩
      simp only [coInvSetColor, Finset.mem_filter, mem_edgeSet]
      have hfu_lt : (f (Fin.rev u)).val < M := hltM _ (f (Fin.rev u)).2
      have hfv_lt : (f (Fin.rev v)).val < M := hltM _ (f (Fin.rev v)).2
      refine ⟨⟨Fin.rev_lt_rev.mpr huv_lt, by simp [graphFlip, G.symm.symm _ _ hadj]⟩, ?_⟩
      change revColorPerm M (f (Fin.rev u)).val < revColorPerm M (f (Fin.rev v)).val at hcol_lt
      simp only [revColorPerm, Equiv.coe_fn_mk, ite_eq_left hfu_lt, ite_eq_left hfv_lt] at hcol_lt
      change (f (Fin.rev v)).val < (f (Fin.rev u)).val
      omega

/-- **Equation (4.5) (Single-block flip identity)**:
for every Dyck graph `H` on `m ≥ 1` vertices, `N_{H^flip, (m)}(q) = N_{H, (m)}(q)`. -/
theorem single_block_flip_dyck {m : ℕ} (hm : 0 < m) {H : LabelledGraph m} [DecidableRel H.Adj]
    (hH : IsDyckGraph H) :
    NPoly (graphFlip H) (Composition.single hm) = NPoly H (Composition.single hm) := by
  apply NPoly_eq_of_NPolyQ_eq
  have h1 := conj_11_1_cocomp hm hH.flip.toCoComp
  have h2 := conj_11_1_cocomp hm hH.toCoComp
  rw [chiG_flip_eq_of_dyck hH] at h1
  have heq := Psi_sum_ext_iff.mp (h1.symm.trans h2) (Composition.single hm)
  have hz_ne : ((Composition.single hm).zComp : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Composition.single hm).zComp_pos)
  have hinv_ne : algebraMap ℚ (Polynomial ℚ) (1 / ((Composition.single hm).zComp : ℚ)) ≠ 0 := by
    intro h0
    have h' := congrArg (fun p : Polynomial ℚ => p * algebraMap ℚ (Polynomial ℚ) ((Composition.single hm).zComp : ℚ)) h0
    rw [zero_mul, ← map_mul, one_div_mul_cancel hz_ne, map_one] at h'
    exact one_ne_zero h'
  exact mul_left_cancel₀ hinv_ne heq

end

end DAdderioDyck
