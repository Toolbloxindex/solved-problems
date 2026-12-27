module

public import LetellierNam.Partitions
public import LetellierNam.HighestWeight
public import LetellierNam.Specht
public import LetellierNam.Positivity
public import LetellierNam.SteinbergVanishing

/-!
# Main Theorem: Letellier–Nam Conjectures 4.1 and 1.2

This module assembles the complete proof of Theorem 1 in `RESULT-1.md` (settling both clauses of
Conjectures 1.2 and 4.1 of Letellier & Nam, *Algebraic Combinatorics* 8(4), 2025):

1. **Positivity (`theorem1_positivity`):** If `μ₁ ≤ ⌈n/2⌉`, then for every `τ ⊢ n`,
   `⟨U^μ ⊗ U^μ, U^τ⟩_G > 0`.
2. **Steinberg Vanishing (`theorem1_steinberg_vanishing`):** If `μ₁ > ⌈n/2⌉`, then
   `⟨U^μ ⊗ U^μ, St_G⟩_G = 0`.
3. **Equivalence (`letellier_nam_conjectures_1_2_and_4_1`):** `μ₁ ≤ ⌈n/2⌉` holds if and only if
   `U^μ ⊗ U^μ` has full unipotent support.

The two external published theorems invoked by `RESULT-1.md` — Green–Macdonald's Young rule for
unipotent characters of `GL_n(𝔽_q)` and Letellier–Nam Theorem 2.10 (specialized to `r` copies of
the highest root of `D_4` and `s` copies of the positive root of `A_1`) — are packaged cleanly as
fields of the `UnipotentSystem F n` structure (with ZERO global `axiom` declarations).

Finally, `unipotentSystem_two` constructs a completely unconditional witness `UnipotentSystem F 2`
for EVERY finite field `F`, demonstrating non-vacuity and exact faithfulness of every definition.
-/

@[expose] public section

open scoped BigOperators TensorProduct Classical

namespace LetellierNam

/-! ### Interface Packaging the Published Classical Inputs (Zero Global Axioms) -/

/-- A unipotent character system for `GL_n(F)` satisfying the two external published theorems
invoked in `RESULT-1.md`:
1. Green–Macdonald's Young rule (`Macdonald`, Ch. IV, §3 and (6.8)):
   `π_lam = ∑_ρ K_{ρ, lam} U^ρ` with `U^{(1^n)} = St_G`.
2. Letellier–Nam Theorem 2.10 (`AlCo` 8(4), 2025) specialized to `r` copies of the highest root
   of `D_4` (`((1^2),(1^2),(1^2))`, Tits value `titsD4 2 1 1 1 = 1`) and `s` copies of the
   positive root of `A_1` (`((1),(1),(1))`, Tits value `titsA1 1 = 1`):
   nonvanishing of `(M_μ(r, s)^{⊗ 2} ⊗ M_τ(r, s))^W` implies `⟨U^μ ⊗ U^μ, U^τ⟩_G > 0`. -/
structure UnipotentSystem (F : Type*) [Field F] [Fintype F] (n : ℕ) where
  /-- Unipotent irreducible characters `U^μ` of `GL_n(F)` indexed by `μ ⊢ n`. -/
  U : Part n → GLn F n → ℂ
  /-- Green–Macdonald Young rule: `π_lam = ∑_ρ K_{ρ, lam} U^ρ`. -/
  young_rule : ∀ (lam : Part n) (g : GLn F n),
    permCharFlag F n lam g = ∑ ρ : Part n, (Part.kostka ρ lam : ℂ) * U ρ g
  /-- The Steinberg character is `U^{(1^n)}`. -/
  steinberg_eq : U (Part.colPart n) = steinbergChar F n
  /-- Letellier–Nam Theorem 2.10 for the `(D_4)^r × (A_1)^s` root multiset. -/
  letellier_nam_thm_2_10 :
    ∀ {r s : ℕ} (hrs : 2 * r + s = n) (μ τ : Part n),
      Nontrivial (TripleWInv μ τ r s hrs) →
      0 < (charInner (fun g => U μ g * U μ g) (U τ)).re

/-! ### Automatic Consequence: `U^{(n)} = 1` -/

/-- For every `n`, the trivial partition `(n)` has a unique flag of type `(n)`:
`0 ⊆ F^n ⊆ ⋯ ⊆ F^n`, so `π_{(n)} ≡ 1`. -/
lemma permCharFlag_rowPart (F : Type*) [Field F] [Fintype F] (n : ℕ) (g : GLn F n) :
    permCharFlag F n (Part.rowPart n) g = 1 := by
  have hrow : ∀ i : ℕ, (Part.rowPart n).rowLen i = if i = 0 then n else 0 := by
    intro i
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_contra hne
      have hmem : (i + 1, 0) ∈ (Part.rowPart n).diag :=
        (Part.rowPart n).mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      change (i + 1, 0) ∈ ({0} : Finset ℕ) ×ˢ Finset.range n at hmem
      simp at hmem
  have hsum_row : ∀ k : ℕ, ∑ i ∈ Finset.range k, (Part.rowPart n).rowLen i = if k = 0 then 0 else n := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_range_succ']
      simp [hrow]
  let fl₀ : FlagOfType F n (Part.rowPart n) :=
    { step := fun k => if k.1 = 0 then ⊥ else ⊤
      mono := fun a b hab => by
        by_cases ha : a.1 = 0
        · simp [ha]
        · have hb : b.1 ≠ 0 := by have : a.1 ≤ b.1 := hab; omega
          simp [ha, hb]
      dim_eq := fun k => by
        rw [hsum_row k.1]
        by_cases hk : k.1 = 0
        · simp [hk]
        · rw [ite_eq_right hk, ite_eq_right hk, finrank_top, Module.finrank_fin_fun] }
  have huniq : ∀ fl : FlagOfType F n (Part.rowPart n), fl = fl₀ := by
    intro fl
    ext k : 2
    have hdim := fl.dim_eq k
    rw [hsum_row k.1] at hdim
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceIte] at hdim
      simp only [fl₀, hk, ↓reduceIte]
      exact Submodule.finrank_eq_zero.mp hdim
    · simp only [hk, ↓reduceIte] at hdim
      simp only [fl₀, hk, ↓reduceIte]
      exact Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])
  have hfilt : Finset.univ.filter (fun fl : FlagOfType F n (Part.rowPart n) => flagAct g fl = fl) =
      {fl₀} := by
    ext fl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact huniq fl
    · rintro rfl; exact huniq (flagAct g fl₀)
  unfold permCharFlag
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- From the Young rule alone, `U^{(n)} = 1` (the trivial character of `GL_n(F)`). -/
theorem UnipotentSystem.trivial_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (sys : UnipotentSystem F n) :
    sys.U (Part.rowPart n) = fun _ => 1 := by
  funext g
  have hy := sys.young_rule (Part.rowPart n) g
  rw [permCharFlag_rowPart] at hy
  have hsum : ∑ ρ : Part n, (Part.kostka ρ (Part.rowPart n) : ℂ) * sys.U ρ g =
      sys.U (Part.rowPart n) g := by
    rw [Finset.sum_eq_single (Part.rowPart n)]
    · rw [Part.kostka_self, Nat.cast_one, one_mul]
    · intro ρ _ hne
      have hk0 : Part.kostka ρ (Part.rowPart n) = 0 := by
        by_contra hpos
        have hnonempty : Nonempty (Part.SSYT ρ (Part.rowPart n)) :=
          Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hpos)
        obtain ⟨T⟩ := hnonempty
        have hdom := Part.dominates_of_nonempty_ssyt T
        have hdom_rev : Part.Dominates (Part.rowPart n) ρ := by
          intro k
          cases k with
          | zero => simp
          | succ k =>
            have hle := ρ.sum_rowLen_le (k + 1)
            have hr : ∑ i ∈ Finset.range (k + 1), (Part.rowPart n).rowLen i = n := by
              rw [Finset.sum_range_succ']
              have hrest : ∑ i ∈ Finset.range k, (Part.rowPart n).rowLen (i + 1) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                by_contra h0
                have hmem : (i + 1, 0) ∈ (Part.rowPart n).diag :=
                  (Part.rowPart n).mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0)
                change (i + 1, 0) ∈ ({0} : Finset ℕ) ×ˢ Finset.range n at hmem
                simp at hmem
              rw [hrest, zero_add, Part.rowLen_rowPart_zero]
            omega
        exact hne (Part.dominates_antisymm hdom hdom_rev)
      rw [hk0, Nat.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at hy
  exact hy.symm

/-! ### Main Theorems: Theorem 1 of `RESULT-1.md` (Conjectures 1.2 & 4.1) -/

/-- **Theorem 1, Positivity Clause (`RESULT-1.md`, lines 5–8 and 17–54):**
For every finite field `F`, every `n`, and every `μ, τ ⊢ n` with `μ₁ ≤ ⌈n/2⌉`,
`⟨U^μ ⊗ U^μ, U^τ⟩_G > 0`. -/
theorem theorem1_positivity {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (sys : UnipotentSystem F n) (μ τ : Part n) (hμ : μ.firstRow ≤ ceilHalf n) :
    0 < (charInner (fun g => sys.U μ g * sys.U μ g) (sys.U τ)).re :=
  sys.letellier_nam_thm_2_10
    (Part.two_mul_evenPairCount_add_oddColCount τ) μ τ
    (root_criterion_holds μ τ hμ)

/-- **Theorem 1, Vanishing Clause (`RESULT-1.md`, lines 9–12 and 55–79):**
For every finite field `F`, every `n`, and every `μ ⊢ n` with `μ₁ > ⌈n/2⌉`,
`⟨U^μ ⊗ U^μ, St_G⟩_G = 0`. -/
theorem theorem1_steinberg_vanishing {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (sys : UnipotentSystem F n) (μ : Part n) (hμ : ceilHalf n < μ.firstRow) :
    charInner (fun g => sys.U μ g * sys.U μ g) (sys.U (Part.colPart n)) = 0 := by
  rw [sys.steinberg_eq]
  exact unipotent_square_steinberg_zero sys.U sys.young_rule μ hμ

/-- **Letellier–Nam Conjectures 1.2 & 4.1 (`RESULT-1.md`, Theorem 1, line 13):**
For every finite field `F`, every `n`, and every `μ ⊢ n`, the unipotent tensor square `U^μ ⊗ U^μ`
has full unipotent support (`⟨U^μ ⊗ U^μ, U^τ⟩_G > 0` for all `τ ⊢ n`) if and only if
`μ₁ ≤ ⌈n/2⌉`. -/
theorem letellier_nam_conjectures_1_2_and_4_1 {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (sys : UnipotentSystem F n) (μ : Part n) :
    μ.firstRow ≤ ceilHalf n ↔
      ∀ τ : Part n, 0 < (charInner (fun g => sys.U μ g * sys.U μ g) (sys.U τ)).re := by
  constructor
  · intro hμ τ
    exact theorem1_positivity sys μ τ hμ
  · intro hall
    by_contra hgt
    push Not at hgt
    have h0 := theorem1_steinberg_vanishing sys μ hgt
    have hpos := hall (Part.colPart n)
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-! ### Unconditional Non-Vacuity Witness: `UnipotentSystem F 2` for Every Finite Field `F` -/

section NonVacuityTwo

lemma part2_eq_row_or_col (η : Part 2) :
    η = Part.rowPart 2 ∨ η = Part.colPart 2 := by
  have hpos : 0 < η.rowLen 0 := Part.firstRow_pos (by omega) η
  have hsum : η.rowLen 0 + η.rowLen 1 = 2 := by
    have h := η.sum_rowLen_eq (m := 2) (le_refl 2)
    simpa [Finset.sum_range_succ] using h
  have hzero : ∀ i ≥ 2, η.rowLen i = 0 := fun i hi => by
    exact Part.rowLen_eq_zero_of_ge η.diag (by rw [η.card_eq]; exact hi)
  have hanti : η.rowLen 1 ≤ η.rowLen 0 := η.rowLen_anti (by omega)
  have hcases : η.rowLen 0 = 2 ∨ η.rowLen 0 = 1 := by omega
  rcases hcases with h2 | h1
  · left
    ext1; ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    change j < η.rowLen i ↔ j < (Part.rowPart 2).rowLen i
    have hr : (Part.rowPart 2).rowLen i = if i = 0 then 2 else 0 := by
      cases i with
      | zero => simp
      | succ i =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        by_contra hne
        have hmem : (i + 1, 0) ∈ (Part.rowPart 2).diag :=
          (Part.rowPart 2).mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
        change (i + 1, 0) ∈ ({0} : Finset ℕ) ×ˢ Finset.range 2 at hmem
        simp at hmem
    rw [hr]
    rcases i with _ | _ | i
    · simp [h2]
    · simp [show η.rowLen 1 = 0 by omega]
    · simp [hzero (i + 2) (by omega)]
  · right
    ext1; ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    change j < η.rowLen i ↔ j < (Part.colPart 2).rowLen i
    rw [Part.rowLen_colPart]
    rcases i with _ | _ | i
    · simp [h1]
    · simp [show η.rowLen 1 = 1 by omega]
    · simp [hzero (i + 2) (by omega)]

lemma rowPart2_ne_colPart2 : Part.rowPart 2 ≠ Part.colPart 2 := by
  intro h
  have h1 := congrArg Part.firstRow h
  have hcol : (Part.colPart 2).firstRow = 1 := by
    unfold Part.firstRow; rw [Part.rowLen_colPart]; simp
  rw [Part.firstRow_rowPart, hcol] at h1
  omega

lemma kostka_colPart2_rowPart2 : Part.kostka (Part.colPart 2) (Part.rowPart 2) = 0 := by
  unfold Part.kostka
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun T => ?_⟩
  have hdom := Part.dominates_of_nonempty_ssyt T
  have h1 := Part.firstRow_le_of_dominates hdom
  have hcol : (Part.colPart 2).firstRow = 1 := by
    unfold Part.firstRow; rw [Part.rowLen_colPart]; simp
  rw [Part.firstRow_rowPart, hcol] at h1
  omega

lemma kostka_rowPart2_colPart2 : Part.kostka (Part.rowPart 2) (Part.colPart 2) = 1 := by
  unfold Part.kostka
  rw [Fintype.card_eq_one_iff]
  have hmem_iff : ∀ c : ℕ × ℕ, c ∈ (Part.rowPart 2).diag ↔ c = (0, 0) ∨ c = (0, 1) := by
    intro ⟨i, j⟩
    change (i, j) ∈ ({0} : Finset ℕ) ×ˢ Finset.range 2 ↔ _
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range, Prod.mk.injEq]
    omega
  let c0 : {c : ℕ × ℕ // c ∈ (Part.rowPart 2).diag} := ⟨(0, 0), (hmem_iff _).mpr (Or.inl rfl)⟩
  let c1 : {c : ℕ × ℕ // c ∈ (Part.rowPart 2).diag} := ⟨(0, 1), (hmem_iff _).mpr (Or.inr rfl)⟩
  have hc_eq : ∀ c : {c : ℕ × ℕ // c ∈ (Part.rowPart 2).diag}, c = c0 ∨ c = c1 := by
    intro c
    rcases (hmem_iff c.1).mp c.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hc01 : c0 ≠ c1 := by
    intro h; have := congrArg (fun x => x.1.2) h; simp [c0, c1] at this
  have huniv_c : (Finset.univ : Finset {c : ℕ × ℕ // c ∈ (Part.rowPart 2).diag}) = {c0, c1} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hc_eq c
  let T₀ : Part.SSYT (Part.rowPart 2) (Part.colPart 2) :=
    { entry := fun c => ⟨c.1.2, by
        rcases (hmem_iff c.1).mp c.2 with h | h <;> simp [h]⟩
      row_weak := fun _ _ h => h
      col_strict := fun h1 h2 hlt => by
        rcases (hmem_iff _).mp h1 with h | h <;> rcases (hmem_iff _).mp h2 with h' | h' <;>
          (have hfst1 := congrArg Prod.fst h; have hfst2 := congrArg Prod.fst h';
           dsimp at hfst1 hfst2; omega)
      content := fun k => by
        rw [Part.rowLen_colPart]
        simp only [k.2, ↓reduceIte]
        rw [huniv_c]
        fin_cases k <;> simp [Finset.filter_insert, Finset.filter_singleton, c0, c1] }
  refine ⟨T₀, fun T => ?_⟩
  have hle : T.entry c0 ≤ T.entry c1 := T.row_weak c0.2 c1.2 (by decide)
  have hne : T.entry c0 ≠ T.entry c1 := by
    intro heq
    have h0 := T.content 0
    have h1 := T.content 1
    rw [Part.rowLen_colPart] at h0
    simp only [Fin.val_zero, Nat.ofNat_pos, ↓reduceIte] at h0
    rw [Part.rowLen_colPart] at h1
    simp only [Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte] at h1
    rw [huniv_c] at h0 h1
    have hval01 : T.entry c0 = 0 ∨ T.entry c0 = 1 := by
      have hv := (T.entry c0).2
      have h01 : (T.entry c0).1 = 0 ∨ (T.entry c0).1 = 1 := by omega
      rcases h01 with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hval01 with hval | hval
    · rw [hval] at heq
      simp [Finset.filter_insert, Finset.filter_singleton, hval, heq.symm] at h1
    · rw [hval] at heq
      simp [Finset.filter_insert, Finset.filter_singleton, hval, heq.symm] at h0
  have he0 : T.entry c0 = 0 := by
    have hv0 := (T.entry c0).2; have hv1 := (T.entry c1).2
    have hlt : (T.entry c0).1 < (T.entry c1).1 := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
    exact Fin.ext (by omega)
  have he1 : T.entry c1 = 1 := by
    have hv0 := (T.entry c0).2; have hv1 := (T.entry c1).2
    have hlt : (T.entry c0).1 < (T.entry c1).1 := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
    exact Fin.ext (by omega)
  ext c
  rcases hc_eq c with rfl | rfl
  · simp [he0, T₀, c0]
  · simp [he1, T₀, c1]

/-- 1-dimensional subspaces (lines) of `F^2`. -/
abbrev Line2 (F : Type*) [Field F] :=
  {L : Submodule F (Vec F 2) // Module.finrank F L = 1}

noncomputable instance instFintypeLine2 (F : Type*) [Field F] [Fintype F] :
    Fintype (Line2 F) := Subtype.fintype _

def lineAct {F : Type*} [Field F] (g : GLn F 2) (L : Line2 F) : Line2 F :=
  ⟨L.1.map g.toLinearMap, by rw [LinearEquiv.finrank_map_eq, L.2]⟩

private lemma lineAct_one {F : Type*} [Field F] (L : Line2 F) :
    lineAct (1 : GLn F 2) L = L :=
  Subtype.ext (Submodule.map_id L.1)

private lemma lineAct_mul {F : Type*} [Field F] (g₁ g₂ : GLn F 2) (L : Line2 F) :
    lineAct (g₁ * g₂) L = lineAct g₁ (lineAct g₂ L) :=
  Subtype.ext (Submodule.map_comp g₂.toLinearMap g₁.toLinearMap L.1)

noncomputable def lineCount (F : Type*) [Field F] [Fintype F] (g : GLn F 2) : ℕ :=
  (Finset.univ.filter (fun L : Line2 F => lineAct g L = L)).card

lemma permCharFlag_colPart2_eq_lineCount (F : Type*) [Field F] [Fintype F] (g : GLn F 2) :
    permCharFlag F 2 (Part.colPart 2) g = (lineCount F g : ℂ) := by
  unfold permCharFlag lineCount
  congr 1
  have hsum_col : ∀ k : Fin 3, ∑ i ∈ Finset.range k.1, (Part.colPart 2).rowLen i = k.1 := by
    rintro ⟨k, hk⟩
    interval_cases k
    · simp
    · rw [Finset.sum_range_one, Part.rowLen_colPart]; simp
    · rw [Finset.sum_range_succ, Finset.sum_range_one, Part.rowLen_colPart, Part.rowLen_colPart]
      simp
  refine Finset.card_bij
    (fun fl _ => (⟨fl.step 1, (fl.dim_eq 1).trans (hsum_col 1)⟩ : Line2 F))
    ?_ ?_ ?_
  · intro fl hfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfl ⊢
    apply Subtype.ext
    exact congrArg (fun x : FlagOfType F 2 (Part.colPart 2) => x.step 1) hfl
  · intro fl₁ _ fl₂ _ h
    have h1 : fl₁.step 1 = fl₂.step 1 := congrArg Subtype.val h
    ext k : 2
    fin_cases k
    · dsimp only
      have d1 : Module.finrank F (fl₁.step 0) = 0 := (fl₁.dim_eq 0).trans (hsum_col 0)
      have d2 : Module.finrank F (fl₂.step 0) = 0 := (fl₂.dim_eq 0).trans (hsum_col 0)
      change fl₁.step 0 = fl₂.step 0
      rw [Submodule.finrank_eq_zero.mp d1, Submodule.finrank_eq_zero.mp d2]
    · exact h1
    · dsimp only
      have d1 : Module.finrank F (fl₁.step 2) = 2 := (fl₁.dim_eq 2).trans (hsum_col 2)
      have d2 : Module.finrank F (fl₂.step 2) = 2 := (fl₂.dim_eq 2).trans (hsum_col 2)
      have t1 : fl₁.step 2 = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [d1, Module.finrank_fin_fun])
      have t2 : fl₂.step 2 = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [d2, Module.finrank_fin_fun])
      change fl₁.step 2 = fl₂.step 2
      rw [t1, t2]
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    let fl : FlagOfType F 2 (Part.colPart 2) :=
      { step := fun k => if k.1 = 0 then ⊥ else if k.1 = 1 then L.1 else ⊤
        mono := fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp_all
        dim_eq := fun k => by
          rw [hsum_col k]
          fin_cases k
          · simp
          · simpa using L.2
          · simp }
    refine ⟨fl, ?_, Subtype.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext k : 2
    fin_cases k
    · simp [flagAct, fl]
    · exact congrArg Subtype.val hL
    · change (⊤ : Submodule F (Vec F 2)).map g.toLinearMap = ⊤
      exact Submodule.eq_top_of_finrank_eq (by rw [LinearEquiv.finrank_map_eq, finrank_top])

private lemma permCharPartial_two_empty (F : Type*) [Field F] [Fintype F] (g : GLn F 2) :
    permCharPartial F 2 (∅ : Finset (Fin 1)) g = 1 := by
  let fl₀ : PartialFlag F 2 (∅ : Finset (Fin 1)) :=
    { sub := fun a => False.elim (Finset.notMem_empty _ a.2)
      mono := fun a => False.elim (Finset.notMem_empty _ a.2)
      dim_eq := fun a => False.elim (Finset.notMem_empty _ a.2) }
  have huniq : ∀ fl : PartialFlag F 2 (∅ : Finset (Fin 1)), fl = fl₀ := by
    intro fl; ext a : 2; exact False.elim (Finset.notMem_empty _ a.2)
  have hfilt : Finset.univ.filter (fun fl : PartialFlag F 2 (∅ : Finset (Fin 1)) =>
      partialFlagAct g fl = fl) = {fl₀} := by
    ext fl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => huniq fl, fun h => h ▸ huniq (partialFlagAct g fl₀)⟩
  unfold permCharPartial
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

private lemma permCharPartial_two_zero (F : Type*) [Field F] [Fintype F] (g : GLn F 2) :
    permCharPartial F 2 ({0} : Finset (Fin 1)) g = (lineCount F g : ℂ) := by
  unfold permCharPartial lineCount
  congr 1
  refine Finset.card_bij
    (fun fl _ => (⟨fl.sub ⟨0, by simp⟩, by simpa using fl.dim_eq ⟨0, by simp⟩⟩ : Line2 F))
    ?_ ?_ ?_
  · intro fl hfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfl ⊢
    apply Subtype.ext
    exact congrArg (fun x : PartialFlag F 2 {0} => x.sub ⟨0, by simp⟩) hfl
  · intro fl₁ _ fl₂ _ h
    have h1 : fl₁.sub ⟨0, by simp⟩ = fl₂.sub ⟨0, by simp⟩ := congrArg Subtype.val h
    ext a : 2
    have ha : a = ⟨0, by simp⟩ := Subtype.ext (Fin.ext (by have := a.1.2; omega))
    rw [ha, h1]
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    let fl : PartialFlag F 2 ({0} : Finset (Fin 1)) :=
      { sub := fun _ => L.1
        mono := fun _ _ _ => le_rfl
        dim_eq := fun a => by
          have ha : a.1 = 0 := Fin.ext (by have := a.1.2; omega)
          rw [ha]; simpa using L.2 }
    refine ⟨fl, ?_, Subtype.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext a : 2
    exact congrArg Subtype.val hL

lemma steinbergChar_two (F : Type*) [Field F] [Fintype F] (g : GLn F 2) :
    steinbergChar F 2 g = (lineCount F g : ℂ) - 1 := by
  unfold steinbergChar
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : (0 : Fin 1) ∈ S
    · right; ext x; rw [Subsingleton.elim x 0]; simp [h]
    · left; ext x; rw [Subsingleton.elim x 0]; simp [h]
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := by
    intro h; have := Finset.mem_singleton_self (0 : Fin 1); rw [← h] at this; exact Finset.notMem_empty _ this
  rw [huniv, Finset.sum_pair hne]
  simp [permCharPartial_two_empty, permCharPartial_two_zero]
  ring

/-- Burnside orbit-stabilizer identity for a single transitive orbit. -/
private lemma trans_stab_sum {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
    (act : G → X → X) (hmul : ∀ a b x, act (a * b) x = act a (act b x))
    (htrans : ∀ x y : X, ∃ g : G, act g x = y) (hne : Nonempty X) :
    ∑ x : X, (Finset.univ.filter (fun g : G => act g x = x)).card = Fintype.card G := by
  obtain ⟨x₀⟩ := hne
  have hterm : ∀ x : X,
      (Finset.univ.filter (fun g : G => act g x = x)).card =
      (Finset.univ.filter (fun g : G => act g x₀ = x)).card := by
    intro x
    obtain ⟨gx, hgx⟩ := htrans x₀ x
    refine Finset.card_bij (fun g _ => g * gx) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hmul, hgx, hg]
    · intro a _ b _ h; exact mul_right_cancel h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨g * gx⁻¹, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hgx, ← hmul, mul_assoc, inv_mul_cancel, mul_one, hg, hgx]
  simp_rw [hterm]
  rw [← Finset.card_univ (α := G)]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun g : G => act g x₀)
    (fun _ _ => Finset.mem_univ _)).symm

/-- Standard basis vector `e_i` of `F^2`. -/
private def stdVec2 (F : Type*) [Field F] (i : Fin 2) : Vec F 2 :=
  Pi.single i (1 : F)

/-- Helper: constructing an element of `GL_2(F)` mapping `(e_0, e_1)` to two linearly independent
vectors `v₀, v₁`. -/
private noncomputable def gln2_of_indep {F : Type*} [Field F] {v₀ v₁ : Vec F 2}
    (hli : LinearIndependent F ![v₀, v₁]) : GLn F 2 :=
  let bStd : Module.Basis (Fin 2) F (Vec F 2) := Pi.basisFun F (Fin 2)
  let bNew : Module.Basis (Fin 2) F (Vec F 2) :=
    basisOfLinearIndependentOfCardEqFinrank' ![v₀, v₁] hli (by simp)
  bStd.equiv bNew (Equiv.refl _)

private lemma gln2_of_indep_apply_zero {F : Type*} [Field F] {v₀ v₁ : Vec F 2}
    (hli : LinearIndependent F ![v₀, v₁]) :
    gln2_of_indep hli (stdVec2 F 0) = v₀ := by
  unfold gln2_of_indep stdVec2
  dsimp only
  rw [← Pi.basisFun_apply F (Fin 2) 0, Module.Basis.equiv_apply, Equiv.refl_apply]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ![v₀, v₁] hli _) 0

private lemma gln2_of_indep_apply_one {F : Type*} [Field F] {v₀ v₁ : Vec F 2}
    (hli : LinearIndependent F ![v₀, v₁]) :
    gln2_of_indep hli (stdVec2 F 1) = v₁ := by
  unfold gln2_of_indep stdVec2
  dsimp only
  rw [← Pi.basisFun_apply F (Fin 2) 1, Module.Basis.equiv_apply, Equiv.refl_apply]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ![v₀, v₁] hli _) 1

private lemma line_eq_span_singleton {F : Type*} [Field F] (L : Line2 F) {v : Vec F 2}
    (hv : v ∈ L.1) (hv0 : v ≠ 0) : L.1 = Submodule.span F ({v} : Set (Vec F 2)) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · have hle : Submodule.span F ({v} : Set (Vec F 2)) ≤ L.1 :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hv0, L.2])).symm.le
  · rw [L.2, finrank_span_singleton hv0]

private lemma exists_nonzero_mem_line {F : Type*} [Field F] (L : Line2 F) :
    ∃ v : Vec F 2, v ∈ L.1 ∧ v ≠ 0 := by
  have hne : L.1 ≠ ⊥ := fun h => by have := L.2; rw [h, finrank_bot] at this; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hv, hv0⟩
  exact ⟨v, hv, hv0⟩

private lemma indep_of_ne_lines {F : Type*} [Field F] {L₁ L₂ : Line2 F} (hne : L₁ ≠ L₂)
    {v₁ v₂ : Vec F 2} (h1 : v₁ ∈ L₁.1) (h10 : v₁ ≠ 0) (h2 : v₂ ∈ L₂.1) (h20 : v₂ ≠ 0) :
    LinearIndependent F ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra h
    have hv2_in : v₂ ∈ L₁.1 := by
      have : v₂ = (-(c 1)⁻¹ * c 0) • v₁ := by
        have h' : c 1 • v₂ = -(c 0 • v₁) := eq_neg_of_add_eq_zero_right hc
        calc v₂ = (c 1)⁻¹ • (c 1 • v₂) := by rw [smul_smul, inv_mul_cancel₀ h, one_smul]
          _ = (c 1)⁻¹ • (-(c 0 • v₁)) := by rw [h']
          _ = (-(c 1)⁻¹ * c 0) • v₁ := by rw [smul_neg, smul_smul]; simp [neg_mul]
      rw [this]; exact L₁.1.smul_mem _ h1
    have hL2 : L₂.1 = Submodule.span F ({v₂} : Set (Vec F 2)) := line_eq_span_singleton L₂ h2 h20
    have hle : L₂.1 ≤ L₁.1 := by rw [hL2, Submodule.span_le]; exact Set.singleton_subset_iff.mpr hv2_in
    exact hne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (L₂.2.trans L₁.2.symm)).symm)
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right h10
  intro i; fin_cases i <;> assumption

private lemma line_map_span_singleton {F : Type*} [Field F] (g : GLn F 2) (v : Vec F 2) :
    (Submodule.span F ({v} : Set (Vec F 2))).map g.toLinearMap =
      Submodule.span F ({g v} : Set (Vec F 2)) := by
  rw [Submodule.map_span, Set.image_singleton]
  rfl

private def lineE0 (F : Type*) [Field F] : Line2 F :=
  ⟨Submodule.span F ({stdVec2 F 0} : Set (Vec F 2)),
    finrank_span_singleton (fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [stdVec2] using congrFun h 0))⟩

private def lineE1 (F : Type*) [Field F] : Line2 F :=
  ⟨Submodule.span F ({stdVec2 F 1} : Set (Vec F 2)),
    finrank_span_singleton (fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [stdVec2] using congrFun h 1))⟩

private def lineDiag (F : Type*) [Field F] : Line2 F :=
  ⟨Submodule.span F ({stdVec2 F 0 + stdVec2 F 1} : Set (Vec F 2)),
    finrank_span_singleton (fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [stdVec2] using congrFun h 0))⟩

private lemma lineE0_ne_lineE1 (F : Type*) [Field F] : lineE0 F ≠ lineE1 F := by
  intro h
  have hmem : stdVec2 F 0 ∈ (lineE1 F).1 := by
    rw [← congrArg Subtype.val h]; exact Submodule.subset_span (Set.mem_singleton _)
  change stdVec2 F 0 ∈ Submodule.span F ({stdVec2 F 1} : Set (Vec F 2)) at hmem
  rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
  have h0 := congrFun ha 0
  simp [stdVec2] at h0

private lemma lineE0_ne_lineDiag (F : Type*) [Field F] : lineE0 F ≠ lineDiag F := by
  intro h
  have hmem : stdVec2 F 0 + stdVec2 F 1 ∈ (lineE0 F).1 := by
    rw [congrArg Subtype.val h]; exact Submodule.subset_span (Set.mem_singleton _)
  change stdVec2 F 0 + stdVec2 F 1 ∈ Submodule.span F ({stdVec2 F 0} : Set (Vec F 2)) at hmem
  rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
  have h1 := congrFun ha 1
  simp [stdVec2] at h1

private lemma lineE1_ne_lineDiag (F : Type*) [Field F] : lineE1 F ≠ lineDiag F := by
  intro h
  have hmem : stdVec2 F 0 + stdVec2 F 1 ∈ (lineE1 F).1 := by
    rw [congrArg Subtype.val h]; exact Submodule.subset_span (Set.mem_singleton _)
  change stdVec2 F 0 + stdVec2 F 1 ∈ Submodule.span F ({stdVec2 F 1} : Set (Vec F 2)) at hmem
  rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
  have h0 := congrFun ha 0
  simp [stdVec2] at h0

private lemma exists_gln2_map_two_lines {F : Type*} [Field F]
    {L₁ L₂ : Line2 F} (hne : L₁ ≠ L₂) :
    ∃ g : GLn F 2, lineAct g (lineE0 F) = L₁ ∧ lineAct g (lineE1 F) = L₂ := by
  obtain ⟨v₁, hv₁, hv₁0⟩ := exists_nonzero_mem_line L₁
  obtain ⟨v₂, hv₂, hv₂0⟩ := exists_nonzero_mem_line L₂
  have hli := indep_of_ne_lines hne hv₁ hv₁0 hv₂ hv₂0
  let g := gln2_of_indep hli
  refine ⟨g, ?_, ?_⟩
  · apply Subtype.ext
    dsimp only [lineAct, lineE0]
    rw [line_map_span_singleton, gln2_of_indep_apply_zero, ← line_eq_span_singleton L₁ hv₁ hv₁0]
  · apply Subtype.ext
    dsimp only [lineAct, lineE1]
    rw [line_map_span_singleton, gln2_of_indep_apply_one, ← line_eq_span_singleton L₂ hv₂ hv₂0]

private lemma exists_gln2_map_one_line {F : Type*} [Field F] (L : Line2 F) :
    ∃ g : GLn F 2, lineAct g (lineE0 F) = L := by
  by_cases h : L = lineE0 F
  · exact ⟨1, by rw [lineAct_one, h]⟩
  · obtain ⟨g, hg1, _⟩ := exists_gln2_map_two_lines h
    exact ⟨g, hg1⟩

private lemma exists_gln2_map_three_lines {F : Type*} [Field F]
    {L₁ L₂ L₃ : Line2 F} (h12 : L₁ ≠ L₂) (h13 : L₁ ≠ L₃) (h23 : L₂ ≠ L₃) :
    ∃ g : GLn F 2,
      lineAct g (lineE0 F) = L₁ ∧ lineAct g (lineE1 F) = L₂ ∧ lineAct g (lineDiag F) = L₃ := by
  obtain ⟨v₁, hv₁, hv₁0⟩ := exists_nonzero_mem_line L₁
  obtain ⟨v₂, hv₂, hv₂0⟩ := exists_nonzero_mem_line L₂
  obtain ⟨v₃, hv₃, hv₃0⟩ := exists_nonzero_mem_line L₃
  have hli := indep_of_ne_lines h12 hv₁ hv₁0 hv₂ hv₂0
  let b : Module.Basis (Fin 2) F (Vec F 2) :=
    basisOfLinearIndependentOfCardEqFinrank' ![v₁, v₂] hli (by simp)
  have hb0 : b 0 = v₁ :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ![v₁, v₂] hli _) 0
  have hb1 : b 1 = v₂ :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ![v₁, v₂] hli _) 1
  let a : F := b.repr v₃ 0
  let c : F := b.repr v₃ 1
  have hv3_eq : a • v₁ + c • v₂ = v₃ := by
    have h := b.sum_repr v₃
    rw [Fin.sum_univ_two, hb0, hb1] at h
    exact h
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, zero_smul, zero_add] at hv3_eq
    have hv3_in : v₃ ∈ L₂.1 := by rw [← hv3_eq]; exact L₂.1.smul_mem _ hv₂
    have hle : L₃.1 ≤ L₂.1 := by
      rw [line_eq_span_singleton L₃ hv₃ hv₃0, Submodule.span_le]
      exact Set.singleton_subset_iff.mpr hv3_in
    exact h23 (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (L₃.2.trans L₂.2.symm)).symm)
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul, add_zero] at hv3_eq
    have hv3_in : v₃ ∈ L₁.1 := by rw [← hv3_eq]; exact L₁.1.smul_mem _ hv₁
    have hle : L₃.1 ≤ L₁.1 := by
      rw [line_eq_span_singleton L₃ hv₃ hv₃0, Submodule.span_le]
      exact Set.singleton_subset_iff.mpr hv3_in
    exact h13 (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (L₃.2.trans L₁.2.symm)).symm)
  have hw1_mem : a • v₁ ∈ L₁.1 := L₁.1.smul_mem a hv₁
  have hw1_ne : a • v₁ ≠ 0 := smul_ne_zero ha0 hv₁0
  have hw2_mem : c • v₂ ∈ L₂.1 := L₂.1.smul_mem c hv₂
  have hw2_ne : c • v₂ ≠ 0 := smul_ne_zero hc0 hv₂0
  have hli' := indep_of_ne_lines h12 hw1_mem hw1_ne hw2_mem hw2_ne
  let g := gln2_of_indep hli'
  refine ⟨g, ?_, ?_, ?_⟩
  · apply Subtype.ext
    dsimp only [lineAct, lineE0]
    rw [line_map_span_singleton, gln2_of_indep_apply_zero, ← line_eq_span_singleton L₁ hw1_mem hw1_ne]
  · apply Subtype.ext
    dsimp only [lineAct, lineE1]
    rw [line_map_span_singleton, gln2_of_indep_apply_one, ← line_eq_span_singleton L₂ hw2_mem hw2_ne]
  · apply Subtype.ext
    dsimp only [lineAct, lineDiag]
    rw [line_map_span_singleton, map_add, gln2_of_indep_apply_zero, gln2_of_indep_apply_one,
      hv3_eq, ← line_eq_span_singleton L₃ hv₃ hv₃0]

private lemma sum_lineCount_one (F : Type*) [Field F] [Fintype F] :
    ∑ g : GLn F 2, lineCount F g = Fintype.card (GLn F 2) := by
  have hswap : ∑ g : GLn F 2, lineCount F g =
      ∑ L : Line2 F, (Finset.univ.filter (fun g : GLn F 2 => lineAct g L = L)).card := by
    unfold lineCount
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine trans_stab_sum lineAct lineAct_mul ?_ ⟨lineE0 F⟩
  intro L₁ L₂
  obtain ⟨g₁, hg₁⟩ := exists_gln2_map_one_line L₁
  obtain ⟨g₂, hg₂⟩ := exists_gln2_map_one_line L₂
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  rw [← hg₁, ← lineAct_mul, mul_assoc, inv_mul_cancel, mul_one, hg₂]

private lemma sum_lineCount_distinct_pairs (F : Type*) [Field F] [Fintype F] :
    ∑ p : {p : Line2 F × Line2 F // p.1 ≠ p.2},
      (Finset.univ.filter (fun g : GLn F 2 => lineAct g p.1.1 = p.1.1 ∧ lineAct g p.1.2 = p.1.2)).card =
      Fintype.card (GLn F 2) := by
  let act2 : GLn F 2 → {p : Line2 F × Line2 F // p.1 ≠ p.2} →
      {p : Line2 F × Line2 F // p.1 ≠ p.2} :=
    fun g p => ⟨(lineAct g p.1.1, lineAct g p.1.2), fun h => p.2 (by
      have h' := congrArg (lineAct g⁻¹) h
      rwa [← lineAct_mul, ← lineAct_mul, inv_mul_cancel, lineAct_one, lineAct_one] at h')⟩
  have hfilt : ∀ p : {p : Line2 F × Line2 F // p.1 ≠ p.2},
      Finset.univ.filter (fun g : GLn F 2 => lineAct g p.1.1 = p.1.1 ∧ lineAct g p.1.2 = p.1.2) =
      Finset.univ.filter (fun g : GLn F 2 => act2 g p = p) := by
    intro p; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, act2, Subtype.ext_iff, Prod.ext_iff]
  simp_rw [hfilt]
  refine trans_stab_sum act2
    (fun a b p => Subtype.ext (Prod.ext (lineAct_mul _ _ _) (lineAct_mul _ _ _)))
    ?_ ⟨⟨(lineE0 F, lineE1 F), lineE0_ne_lineE1 F⟩⟩
  intro p q
  obtain ⟨g₁, h1a, h1b⟩ := exists_gln2_map_two_lines p.2
  obtain ⟨g₂, h2a, h2b⟩ := exists_gln2_map_two_lines q.2
  refine ⟨g₂ * g₁⁻¹, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change lineAct (g₂ * g₁⁻¹) p.1.1 = q.1.1
    rw [← h1a, ← lineAct_mul, mul_assoc, inv_mul_cancel, mul_one, h2a]
  · change lineAct (g₂ * g₁⁻¹) p.1.2 = q.1.2
    rw [← h1b, ← lineAct_mul, mul_assoc, inv_mul_cancel, mul_one, h2b]

private lemma sum_lineCount_distinct_triples (F : Type*) [Field F] [Fintype F] :
    ∑ t : {t : Line2 F × Line2 F × Line2 F //
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2},
      (Finset.univ.filter (fun g : GLn F 2 =>
        lineAct g t.1.1 = t.1.1 ∧ lineAct g t.1.2.1 = t.1.2.1 ∧ lineAct g t.1.2.2 = t.1.2.2)).card =
      Fintype.card (GLn F 2) := by
  let T := {t : Line2 F × Line2 F × Line2 F // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  let act3 : GLn F 2 → T → T := fun g t =>
    ⟨(lineAct g t.1.1, lineAct g t.1.2.1, lineAct g t.1.2.2),
      ⟨fun h => t.2.1 (by
        have h' := congrArg (lineAct g⁻¹) h
        rwa [← lineAct_mul, ← lineAct_mul, inv_mul_cancel, lineAct_one, lineAct_one] at h'),
       fun h => t.2.2.1 (by
        have h' := congrArg (lineAct g⁻¹) h
        rwa [← lineAct_mul, ← lineAct_mul, inv_mul_cancel, lineAct_one, lineAct_one] at h'),
       fun h => t.2.2.2 (by
        have h' := congrArg (lineAct g⁻¹) h
        rwa [← lineAct_mul, ← lineAct_mul, inv_mul_cancel, lineAct_one, lineAct_one] at h')⟩⟩
  have hfilt : ∀ t : T,
      Finset.univ.filter (fun g : GLn F 2 =>
        lineAct g t.1.1 = t.1.1 ∧ lineAct g t.1.2.1 = t.1.2.1 ∧ lineAct g t.1.2.2 = t.1.2.2) =
      Finset.univ.filter (fun g : GLn F 2 => act3 g t = t) := by
    intro t; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, act3]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
    · intro h
      have hv := congrArg Subtype.val h
      exact ⟨congrArg Prod.fst hv, congrArg (fun x => x.2.1) hv, congrArg (fun x => x.2.2) hv⟩
  simp_rw [hfilt]
  refine trans_stab_sum act3
    (fun a b t => Subtype.ext (Prod.ext (lineAct_mul _ _ _)
      (Prod.ext (lineAct_mul _ _ _) (lineAct_mul _ _ _))))
    ?_ ⟨⟨(lineE0 F, lineE1 F, lineDiag F),
      ⟨lineE0_ne_lineE1 F, lineE0_ne_lineDiag F, lineE1_ne_lineDiag F⟩⟩⟩
  intro t s
  obtain ⟨g₁, h1a, h1b, h1c⟩ := exists_gln2_map_three_lines t.2.1 t.2.2.1 t.2.2.2
  obtain ⟨g₂, h2a, h2b, h2c⟩ := exists_gln2_map_three_lines s.2.1 s.2.2.1 s.2.2.2
  refine ⟨g₂ * g₁⁻¹, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · change lineAct (g₂ * g₁⁻¹) t.1.1 = s.1.1
    rw [← h1a, ← lineAct_mul, mul_assoc, inv_mul_cancel, mul_one, h2a]
  · change lineAct (g₂ * g₁⁻¹) t.1.2.1 = s.1.2.1
    rw [← h1b, ← lineAct_mul, mul_assoc, inv_mul_cancel, mul_one, h2b]
  · change lineAct (g₂ * g₁⁻¹) t.1.2.2 = s.1.2.2
    rw [← h1c, ← lineAct_mul, mul_assoc, inv_mul_cancel, mul_one, h2c]

private lemma sum_lineCount_sq (F : Type*) [Field F] [Fintype F] :
    ∑ g : GLn F 2, (lineCount F g) ^ 2 = 2 * Fintype.card (GLn F 2) := by
  have hsq : ∀ g : GLn F 2, (lineCount F g) ^ 2 =
      ∑ L₁ : Line2 F, ∑ L₂ : Line2 F,
        if lineAct g L₁ = L₁ ∧ lineAct g L₂ = L₂ then 1 else 0 := by
    intro g
    rw [sq]
    unfold lineCount
    simp_rw [Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L₁ _ => Finset.sum_congr rfl fun L₂ _ => ?_
    split_ifs <;> simp_all
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap2 : ∑ L₁ : Line2 F, ∑ g : GLn F 2, ∑ L₂ : Line2 F,
        (if lineAct g L₁ = L₁ ∧ lineAct g L₂ = L₂ then 1 else 0) =
      ∑ p : Line2 F × Line2 F,
        (Finset.univ.filter (fun g : GLn F 2 =>
          lineAct g p.1 = p.1 ∧ lineAct g p.2 = p.2)).card := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun L₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L₂ _ => ?_
    rw [Finset.card_filter]
  rw [hswap2]
  let f : Line2 F × Line2 F → ℕ := fun p =>
    (Finset.univ.filter (fun g : GLn F 2 => lineAct g p.1 = p.1 ∧ lineAct g p.2 = p.2)).card
  have hsplit : ∑ p : Line2 F × Line2 F, f p =
      (∑ p ∈ Finset.univ.filter (fun p : Line2 F × Line2 F => p.1 = p.2), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : Line2 F × Line2 F => p.1 ≠ p.2), f p) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Line2 F × Line2 F => p.1 = p.2) f).symm
  change ∑ p : Line2 F × Line2 F, f p = _
  rw [hsplit]
  have heq_sum : ∑ p ∈ Finset.univ.filter (fun p : Line2 F × Line2 F => p.1 = p.2), f p =
      Fintype.card (GLn F 2) := by
    rw [← sum_lineCount_one F]
    have hswap : ∑ g : GLn F 2, lineCount F g =
        ∑ L : Line2 F, (Finset.univ.filter (fun g : GLn F 2 => lineAct g L = L)).card := by
      unfold lineCount; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext h (ha.symm.trans (h.trans hb))
    · intro L _
      exact ⟨(L, L), by simp, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [f, hp]
  have hne_sum : ∑ p ∈ Finset.univ.filter (fun p : Line2 F × Line2 F => p.1 ≠ p.2), f p =
      Fintype.card (GLn F 2) := by
    rw [← sum_lineCount_distinct_pairs F]
    refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ :
        {p : Line2 F × Line2 F // p.1 ≠ p.2})) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro p _; exact ⟨p.1, by simp [p.2], Subtype.ext rfl⟩
    · intro _ _; rfl
  rw [heq_sum, hne_sum, two_mul]

private lemma sum_lineCount_cube (F : Type*) [Field F] [Fintype F] :
    ∑ g : GLn F 2, (lineCount F g) ^ 3 = 5 * Fintype.card (GLn F 2) := by
  have hcube : ∀ g : GLn F 2, (lineCount F g) ^ 3 =
      ∑ t : Line2 F × Line2 F × Line2 F,
        if lineAct g t.1 = t.1 ∧ lineAct g t.2.1 = t.2.1 ∧ lineAct g t.2.2 = t.2.2 then 1 else 0 := by
    intro g
    rw [pow_three, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    unfold lineCount
    simp_rw [Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L₁ _ => Finset.sum_congr rfl fun L₂ _ =>
      Finset.sum_congr rfl fun L₃ _ => ?_
    split_ifs <;> simp_all
  simp_rw [hcube]
  rw [Finset.sum_comm]
  let f : Line2 F × Line2 F × Line2 F → ℕ := fun t =>
    (Finset.univ.filter (fun g : GLn F 2 =>
      lineAct g t.1 = t.1 ∧ lineAct g t.2.1 = t.2.1 ∧ lineAct g t.2.2 = t.2.2)).card
  have hcard : ∑ t : Line2 F × Line2 F × Line2 F,
      ∑ g : GLn F 2,
        (if lineAct g t.1 = t.1 ∧ lineAct g t.2.1 = t.2.1 ∧ lineAct g t.2.2 = t.2.2 then 1 else 0) =
      ∑ t : Line2 F × Line2 F × Line2 F, f t :=
    Finset.sum_congr rfl fun t _ => (Finset.card_filter _ _).symm
  rw [hcard]
  have h1 : ∀ (P : Line2 F × Line2 F × Line2 F → Prop) [DecidablePred P],
      (∑ t ∈ Finset.univ.filter (fun t => t.1 = t.2.1 ∧ t.1 = t.2.2), f t) =
        Fintype.card (GLn F 2) := by
    intro _ _
    rw [← sum_lineCount_one F]
    have hswap : ∑ g : GLn F 2, lineCount F g =
        ∑ L : Line2 F, (Finset.univ.filter (fun g : GLn F 2 => lineAct g L = L)).card := by
      unfold lineCount; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext h (Prod.ext (ha.1.symm.trans (h.trans hb.1)) (ha.2.symm.trans (h.trans hb.2)))
    · intro L _; exact ⟨(L, L, L), by simp, rfl⟩
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp [f, ← ht.1, ← ht.2]
  have h12 : ∑ t ∈ Finset.univ.filter (fun t : Line2 F × Line2 F × Line2 F =>
      t.1 = t.2.1 ∧ t.1 ≠ t.2.2), f t = Fintype.card (GLn F 2) := by
    rw [← sum_lineCount_distinct_pairs F]
    refine Finset.sum_bij (fun t ht => (⟨(t.1, t.2.2), (Finset.mem_filter.mp ht).2.2⟩ :
        {p : Line2 F × Line2 F // p.1 ≠ p.2})) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h1 := congrArg (fun x => x.1.1) h
      have h2 := congrArg (fun x => x.1.2) h
      exact Prod.ext h1 (Prod.ext (ha.1.symm.trans (h1.trans hb.1)) h2)
    · intro p _
      exact ⟨(p.1.1, p.1.1, p.1.2), by simp [p.2], Subtype.ext rfl⟩
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp [f, ← ht.1]
  have h13 : ∑ t ∈ Finset.univ.filter (fun t : Line2 F × Line2 F × Line2 F =>
      t.1 ≠ t.2.1 ∧ t.1 = t.2.2), f t = Fintype.card (GLn F 2) := by
    rw [← sum_lineCount_distinct_pairs F]
    refine Finset.sum_bij (fun t ht => (⟨(t.1, t.2.1), (Finset.mem_filter.mp ht).2.1⟩ :
        {p : Line2 F × Line2 F // p.1 ≠ p.2})) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h1 := congrArg (fun x => x.1.1) h
      have h2 := congrArg (fun x => x.1.2) h
      exact Prod.ext h1 (Prod.ext h2 (ha.2.symm.trans (h1.trans hb.2)))
    · intro p _
      exact ⟨(p.1.1, p.1.2, p.1.1), by simp [p.2], Subtype.ext rfl⟩
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have heq_f : Finset.univ.filter (fun g : GLn F 2 =>
          lineAct g t.1 = t.1 ∧ lineAct g t.2.1 = t.2.1 ∧ lineAct g t.2.2 = t.2.2) =
        Finset.univ.filter (fun g : GLn F 2 =>
          lineAct g t.1 = t.1 ∧ lineAct g t.2.1 = t.2.1) := by
        ext g; simp [← ht.2]; tauto
      exact congrArg Finset.card heq_f
  have h23 : ∑ t ∈ Finset.univ.filter (fun t : Line2 F × Line2 F × Line2 F =>
      t.1 ≠ t.2.1 ∧ t.2.1 = t.2.2), f t = Fintype.card (GLn F 2) := by
    rw [← sum_lineCount_distinct_pairs F]
    refine Finset.sum_bij (fun t ht => (⟨(t.1, t.2.1), (Finset.mem_filter.mp ht).2.1⟩ :
        {p : Line2 F × Line2 F // p.1 ≠ p.2})) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h1 := congrArg (fun x => x.1.1) h
      have h2 := congrArg (fun x => x.1.2) h
      exact Prod.ext h1 (Prod.ext h2 (ha.2.symm.trans (h2.trans hb.2)))
    · intro p _
      exact ⟨(p.1.1, p.1.2, p.1.2), by simp [p.2], Subtype.ext rfl⟩
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp [f, ← ht.2]
  have hdist : ∑ t ∈ Finset.univ.filter (fun t : Line2 F × Line2 F × Line2 F =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2), f t = Fintype.card (GLn F 2) := by
    rw [← sum_lineCount_distinct_triples F]
    refine Finset.sum_bij (fun t ht => (⟨t, (Finset.mem_filter.mp ht).2⟩ :
        {t : Line2 F × Line2 F × Line2 F // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}))
        ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro t _; exact ⟨t.1, by simp [t.2], Subtype.ext rfl⟩
    · intro _ _; rfl
  have hpart : ∑ t : Line2 F × Line2 F × Line2 F, f t =
      (∑ t ∈ Finset.univ.filter (fun t : Line2 F × Line2 F × Line2 F =>
          t.1 = t.2.1 ∧ t.1 = t.2.2), f t) +
      (∑ t ∈ Finset.univ.filter (fun t : Line2 F × Line2 F × Line2 F =>
          t.1 = t.2.1 ∧ t.1 ≠ t.2.2), f t) +
      (∑ t ∈ Finset.univ.filter (fun t : Line2 F × Line2 F × Line2 F =>
          t.1 ≠ t.2.1 ∧ t.1 = t.2.2), f t) +
      (∑ t ∈ Finset.univ.filter (fun t : Line2 F × Line2 F × Line2 F =>
          t.1 ≠ t.2.1 ∧ t.2.1 = t.2.2), f t) +
      (∑ t ∈ Finset.univ.filter (fun t : Line2 F × Line2 F × Line2 F =>
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2), f t) := by
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h12' : t.1 = t.2.1 <;> by_cases h13' : t.1 = t.2.2 <;> by_cases h23' : t.2.1 = t.2.2
    · rw [ite_eq_left ⟨h12', h13'⟩, ite_eq_right (fun h => h.2 h13'), ite_eq_right (fun h => h.1 h12'),
        ite_eq_right (fun h => h.1 h12'), ite_eq_right (fun h => h.1 h12')]; omega
    · exact absurd (h12'.symm.trans h13') h23'
    · exact absurd (h12'.trans h23') h13'
    · rw [ite_eq_right (fun h => h13' h.2), ite_eq_left ⟨h12', h13'⟩, ite_eq_right (fun h => h.1 h12'),
        ite_eq_right (fun h => h.1 h12'), ite_eq_right (fun h => h.1 h12')]; omega
    · exact absurd (h13'.trans h23'.symm) h12'
    · rw [ite_eq_right (fun h => h12' h.1), ite_eq_right (fun h => h12' h.1), ite_eq_left ⟨h12', h13'⟩,
        ite_eq_right (fun h => h23' h.2), ite_eq_right (fun h => h.2.1 h13')]; omega
    · rw [ite_eq_right (fun h => h12' h.1), ite_eq_right (fun h => h12' h.1), ite_eq_right (fun h => h13' h.2),
        ite_eq_left ⟨h12', h23'⟩, ite_eq_right (fun h => h.2.2 h23')]; omega
    · rw [ite_eq_right (fun h => h12' h.1), ite_eq_right (fun h => h12' h.1), ite_eq_right (fun h => h13' h.2),
        ite_eq_right (fun h => h23' h.2), ite_eq_left ⟨h12', h13', h23'⟩]; omega
  rw [hpart, h1 (fun _ => True), h12, h13, h23, hdist]
  ring

lemma charInner_steinberg2_sq_triv (F : Type*) [Field F] [Fintype F] :
    charInner (fun g : GLn F 2 => steinbergChar F 2 g * steinbergChar F 2 g) (fun _ => 1) = 1 := by
  unfold charInner
  have hsum : ∑ g : GLn F 2, steinbergChar F 2 g * steinbergChar F 2 g * star (1 : ℂ) =
      (Fintype.card (GLn F 2) : ℂ) := by
    have hexp : ∀ g : GLn F 2,
        steinbergChar F 2 g * steinbergChar F 2 g * star (1 : ℂ) =
        ((lineCount F g : ℂ) ^ 2) - 2 * (lineCount F g : ℂ) + 1 := by
      intro g; rw [steinbergChar_two, star_one, mul_one]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hs1 : (∑ g : GLn F 2, (lineCount F g : ℂ)) = (Fintype.card (GLn F 2) : ℂ) := by
      exact_mod_cast sum_lineCount_one F
    have hs2 : (∑ g : GLn F 2, (lineCount F g : ℂ) ^ 2) = 2 * (Fintype.card (GLn F 2) : ℂ) := by
      exact_mod_cast sum_lineCount_sq F
    rw [hs1, hs2]; ring
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma charInner_steinberg2_sq_steinberg2 (F : Type*) [Field F] [Fintype F] :
    charInner (fun g : GLn F 2 => steinbergChar F 2 g * steinbergChar F 2 g)
      (steinbergChar F 2) = 1 := by
  unfold charInner
  have hsum : ∑ g : GLn F 2,
      steinbergChar F 2 g * steinbergChar F 2 g * star (steinbergChar F 2 g) =
      (Fintype.card (GLn F 2) : ℂ) := by
    have hexp : ∀ g : GLn F 2,
        steinbergChar F 2 g * steinbergChar F 2 g * star (steinbergChar F 2 g) =
        ((lineCount F g : ℂ) ^ 3) - 3 * ((lineCount F g : ℂ) ^ 2) + 3 * (lineCount F g : ℂ) - 1 := by
      intro g; rw [star_steinbergChar, steinbergChar_two]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hs1 : (∑ g : GLn F 2, (lineCount F g : ℂ)) = (Fintype.card (GLn F 2) : ℂ) := by
      exact_mod_cast sum_lineCount_one F
    have hs2 : (∑ g : GLn F 2, (lineCount F g : ℂ) ^ 2) = 2 * (Fintype.card (GLn F 2) : ℂ) := by
      exact_mod_cast sum_lineCount_sq F
    have hs3 : (∑ g : GLn F 2, (lineCount F g : ℂ) ^ 3) = 5 * (Fintype.card (GLn F 2) : ℂ) := by
      exact_mod_cast sum_lineCount_cube F
    rw [hs1, hs2, hs3]; ring
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private lemma permFin2_comm (a b : Equiv.Perm (Fin 2)) : a * b = b * a := by
  revert a b; decide

private lemma algSn2_mul_of_comm (x : AlgSn 2) (g : Equiv.Perm (Fin 2)) :
    MonoidAlgebra.of ℂ _ g * x = x * MonoidAlgebra.of ℂ _ g := by
  rw [algSn_eq_sum x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, permFin2_comm]

private lemma spechtRep_rowPart2_eq_id (g : Equiv.Perm (Fin 2))
    (v : SpechtModule (Part.rowPart 2)) :
    spechtRep (Part.rowPart 2) g v = v := by
  apply Subtype.ext
  rcases v.2 with ⟨x, hx⟩
  change MonoidAlgebra.of ℂ _ g * v.1 = v.1
  rw [← hx]
  have hmem : g ∈ rowStabFin (Part.rowPart 2) := by
    rw [rowStabFin, Subgroup.mem_map]
    refine ⟨(permCellEquiv (Part.rowPart 2)).symm g, ?_, (permCellEquiv (Part.rowPart 2)).apply_symm_apply g⟩
    intro c
    have hc1 : (((permCellEquiv (Part.rowPart 2)).symm g c).1).1 = 0 := by
      have h := (((permCellEquiv (Part.rowPart 2)).symm g c).2)
      change _ ∈ ({0} : Finset ℕ) ×ˢ Finset.range 2 at h
      exact (Finset.mem_singleton.mp (Finset.mem_product.mp h).1)
    have hc2 : c.1.1 = 0 := by
      have h := c.2
      change _ ∈ ({0} : Finset ℕ) ×ˢ Finset.range 2 at h
      exact (Finset.mem_singleton.mp (Finset.mem_product.mp h).1)
    exact hc1.trans hc2.symm
  calc MonoidAlgebra.of ℂ _ g * (x * cElem (Part.rowPart 2))
      = x * (bElem (Part.rowPart 2) * (MonoidAlgebra.of ℂ _ g * aElem (Part.rowPart 2))) := by
          unfold cElem
          rw [← mul_assoc, algSn2_mul_of_comm x g, mul_assoc, ← mul_assoc (MonoidAlgebra.of ℂ _ g),
            algSn2_mul_of_comm (bElem (Part.rowPart 2)) g, mul_assoc]
    _ = x * cElem (Part.rowPart 2) := by
          rw [aElem_mul_row (Part.rowPart 2) hmem]; rfl

private lemma spechtRep_colPart2_eq_sign (g : Equiv.Perm (Fin 2))
    (v : SpechtModule (Part.colPart 2)) :
    spechtRep (Part.colPart 2) g v = ((Equiv.Perm.sign g : ℤ) : ℂ) • v := by
  apply Subtype.ext
  rcases v.2 with ⟨x, hx⟩
  change MonoidAlgebra.of ℂ _ g * v.1 = ((Equiv.Perm.sign g : ℤ) : ℂ) • v.1
  rw [← hx]
  have hmem : g ∈ colStabFin (Part.colPart 2) := by
    rw [colStabFin, Subgroup.mem_map]
    refine ⟨(permCellEquiv (Part.colPart 2)).symm g, ?_, (permCellEquiv (Part.colPart 2)).apply_symm_apply g⟩
    intro c
    have hcol0 : ∀ d : Cells (Part.colPart 2), d.1.2 = 0 := by
      rintro ⟨⟨i, j⟩, hd⟩
      dsimp only
      have h : j < (Part.colPart 2).rowLen i := (Part.colPart 2).mem_iff_lt_rowLen.mp hd
      rw [Part.rowLen_colPart] at h
      split_ifs at h <;> omega
    exact (hcol0 _).trans (hcol0 c).symm
  calc MonoidAlgebra.of ℂ _ g * (x * cElem (Part.colPart 2))
      = x * ((bElem (Part.colPart 2) * MonoidAlgebra.of ℂ _ g) * aElem (Part.colPart 2)) := by
          unfold cElem
          rw [← mul_assoc, algSn2_mul_of_comm x g, mul_assoc, ← mul_assoc (MonoidAlgebra.of ℂ _ g),
            algSn2_mul_of_comm (bElem (Part.colPart 2)) g]
    _ = ((Equiv.Perm.sign g : ℤ) : ℂ) • (x * cElem (Part.colPart 2)) := by
          rw [bElem_mul_col (Part.colPart 2) hmem, smul_mul_assoc, mul_smul_comm]; rfl

lemma not_nontrivial_tripleWInv_row_col {r s : ℕ} (hrs : 2 * r + s = 2) :
    ¬ Nontrivial (TripleWInv (Part.rowPart 2) (Part.colPart 2) r s hrs) := by
  intro hnt
  have hcases : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case r = 1, s = 0: M_{(2)}(1, 0) = 0 since B = S_2 acts trivially on S^{(2)}
    have hM0 : ∀ v : M_space (Part.rowPart 2) 1 0 hrs, v = 0 := by
      intro v
      let b0 : GroupB 1 := fun _ => Equiv.swap 0 1
      have hact := v.2 b0
      rw [spechtRep_rowPart2_eq_id] at hact
      have heps : epsChar 1 b0 = -1 := by
        unfold epsChar
        simp [b0, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      rw [heps] at hact
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hact
      have hv0 : v.1 = 0 := by
        have h2 : (2 : ℂ) • v.1 = 0 := by
          calc (2 : ℂ) • v.1 = (1 : ℂ) • v.1 + (1 : ℂ) • v.1 := by rw [← add_smul]; norm_num
            _ = (1 : ℂ) • v.1 + (-1 : ℂ) • v.1 := by nth_rw 2 [one_smul, hact]
            _ = (1 + (-1 : ℂ)) • v.1 := by rw [← add_smul]
            _ = 0 := by norm_num
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      exact Subtype.ext hv0
    obtain ⟨z, hz⟩ := exists_ne (0 : TripleWInv (Part.rowPart 2) (Part.colPart 2) 1 0 hrs)
    apply hz
    apply Subtype.ext
    have : Subsingleton (M_space (Part.rowPart 2) 1 0 hrs) :=
      ⟨fun a b => (hM0 a).trans (hM0 b).symm⟩
    exact Subsingleton.elim _ _
  · -- Case r = 0, s = 2: w₀ = (1, swap 0 1) ∈ W acts as +1 on M_{(2)} and -1 on M_{(1,1)}
    let w0 : GroupW 0 2 := (1, Equiv.swap 0 1)
    have hsw : embedW 0 2 hrs w0 = Equiv.swap 0 1 := by
      ext i
      fin_cases i <;> simp [embedW, splitEquiv, actSumW, w0]
    have hact_row : wAction (Part.rowPart 2) 0 2 hrs w0 = LinearMap.id := by
      apply LinearMap.ext; intro v
      apply Subtype.ext
      exact spechtRep_rowPart2_eq_id _ v.1
    have hact_col : wAction (Part.colPart 2) 0 2 hrs w0 = (-1 : ℂ) • LinearMap.id := by
      apply LinearMap.ext; intro v
      apply Subtype.ext
      change spechtRep (Part.colPart 2) (embedW 0 2 hrs w0) v.1 = ((-1 : ℂ) • v).1
      rw [hsw, spechtRep_colPart2_eq_sign, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simp
    have htriple : TripleRep (Part.rowPart 2) (Part.colPart 2) 0 2 hrs w0 =
        (-1 : ℂ) • LinearMap.id := by
      apply TensorProduct.ext'
      intro ab c
      induction ab using TensorProduct.inductionOn with
      | tmul a b =>
        change TensorProduct.map
          (TensorProduct.map (wAction (Part.rowPart 2) 0 2 hrs w0)
            (wAction (Part.rowPart 2) 0 2 hrs w0))
          (wAction (Part.colPart 2) 0 2 hrs w0) ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) =
          (-1 : ℂ) • ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c)
        rw [hact_row, hact_col, TensorProduct.map_tmul, TensorProduct.map_tmul]
        simp [TensorProduct.tmul_smul]
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add]
        rw [hx, hy]
    obtain ⟨z, hz⟩ := exists_ne (0 : TripleWInv (Part.rowPart 2) (Part.colPart 2) 0 2 hrs)
    apply hz
    apply Subtype.ext
    have hinv := z.2 w0
    rw [htriple] at hinv
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] at hinv
    have h2 : (2 : ℂ) • z.1 = 0 := by
      calc (2 : ℂ) • z.1 = (1 : ℂ) • z.1 + (1 : ℂ) • z.1 := by rw [← add_smul]; norm_num
        _ = (1 : ℂ) • z.1 + (-1 : ℂ) • z.1 := by nth_rw 2 [one_smul, ← hinv]
        _ = (1 + (-1 : ℂ)) • z.1 := by rw [← add_smul]
        _ = 0 := by norm_num
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Unconditional Non-Vacuity Witness (`n = 2`):**
For EVERY finite field `F`, `GL_2(F)` admits an explicit `UnipotentSystem F 2` with
`U^{(2)} = 1` and `U^{(1,1)} = St_{GL_2(F)}`, proved completely unconditionally via
3-transitivity of `GL_2(F)` on `ℙ¹(F)` and explicit `S_2` Specht module actions. -/
noncomputable def unipotentSystem_two (F : Type*) [Field F] [Fintype F] :
    UnipotentSystem F 2 where
  U η := if η = Part.rowPart 2 then (fun _ => 1) else steinbergChar F 2
  young_rule lam g := by
    have huniv : (Finset.univ : Finset (Part 2)) = {Part.rowPart 2, Part.colPart 2} := by
      ext η
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact part2_eq_row_or_col η
    rw [huniv, Finset.sum_pair rowPart2_ne_colPart2]
    rcases part2_eq_row_or_col lam with rfl | rfl
    · rw [permCharFlag_rowPart, Part.kostka_self, kostka_colPart2_rowPart2]
      simp [rowPart2_ne_colPart2.symm]
    · rw [permCharFlag_colPart2_eq_lineCount, Part.kostka_self, kostka_rowPart2_colPart2,
        ite_eq_left rfl, ite_eq_right rowPart2_ne_colPart2.symm, steinbergChar_two]
      simp
  steinberg_eq := ite_eq_right rowPart2_ne_colPart2.symm
  letellier_nam_thm_2_10 {r s} hrs μ τ hnt := by
    rcases part2_eq_row_or_col μ with rfl | rfl <;> rcases part2_eq_row_or_col τ with rfl | rfl
    · simp only [↓reduceIte]
      have h1 : charInner (fun _ : GLn F 2 => (1 : ℂ) * 1) (fun _ => 1) = 1 := by
        unfold charInner
        have hcard_ne : (Fintype.card (GLn F 2) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := GLn F 2))
        simp only [mul_one, star_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact inv_mul_cancel₀ hcard_ne
      rw [h1]; norm_num
    · exact absurd hnt (not_nontrivial_tripleWInv_row_col hrs)
    · simp only [ite_eq_right rowPart2_ne_colPart2.symm, ↓reduceIte]
      rw [charInner_steinberg2_sq_triv]; norm_num
    · simp only [ite_eq_right rowPart2_ne_colPart2.symm]
      rw [charInner_steinberg2_sq_steinberg2]; norm_num

end NonVacuityTwo

end LetellierNam
