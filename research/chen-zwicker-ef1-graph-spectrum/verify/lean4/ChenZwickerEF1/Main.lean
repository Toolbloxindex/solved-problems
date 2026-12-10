import ChenZwickerEF1.Impossibility
import ChenZwickerEF1.N3CM
import ChenZwickerEF1.Tail

/-!
# Main Theorems and Non-Vacuity Controls (`Theorem 1.1` and `Corollary 1.2`)

This module exports the headline theorems establishing the exact non-unimodal `EF1_outer`
spectrum `<yes, no, yes, no, YES>` of the 8-vertex, 12-edge connected graph `G_8^+` and
disproving Chen and Zwicker (AAMAS 2024, Conjecture 1):

* `G8_exact_spectrum`: Exact per-regime spectrum matching the strongest valuation classes
  (`n = 1` `AM`, `n = 2` `CA`, `n = 3` `CM`, `n = 4` `CA`, `n = 5` `AM`, `n ≥ 6` `AM`).
* `G8_exact_spectrum_CA`: Exact `<yes, no, yes, no, YES>` spectrum for common additive (`CA`)
  valuations across all `n ≥ 1`.
* `G8_exact_spectrum_CM`: Exact `<yes, no, yes, no, YES>` spectrum for common monotone (`CM`)
  valuations across all `n ≥ 1`.
* `chen_zwicker_conjecture1_false`: Existential disproof of Chen and Zwicker Conjecture 1
  simultaneously for `CA` and `CM`, under both `EF1_outer` and plain `EF1`.
* Non-vacuity control theorems (`G8_control_structure`, `G8_n2_uniform_yes`,
  `G8_n3_w2_explicit_yes`, `K3_unimodal_control`).
-/

namespace ChenZwickerEF1

/-- **Theorem 1.1 (Strongest per-regime form)**: Exact spectrum `<yes, no, yes, no, YES>`
of `G_8^+` with optimal valuation-class strength at every `n ≥ 1`. -/
theorem G8_exact_spectrum :
    YesEF1Outer G8 (AMClass G8) 1 ∧
    NoPlainEF1  G8 (CAClass G8) 2 ∧
    YesEF1Outer G8 (CMClass G8) 3 ∧
    NoPlainEF1  G8 (CAClass G8) 4 ∧
    YesEF1Outer G8 (AMClass G8) 5 ∧
    (∀ n, 6 ≤ n → YesEF1Outer G8 (AMClass G8) n) :=
  ⟨G8_n1_yes_AM, G8_n2_no_CA, G8_n3_yes_CM, G8_n4_no_CA, G8_n5_yes_AM, G8_tail_yes_AM⟩

/-- Helper combining `n = 5` and `n ≥ 6` into the unending `AM` tail `n ≥ 5`. -/
theorem G8_ge5_yes_AM : ∀ n : ℕ, 5 ≤ n → YesEF1Outer G8 (AMClass G8) n := by
  intro n hn
  by_cases h5 : n = 5
  · subst h5; exact G8_n5_yes_AM
  · exact G8_tail_yes_AM n (by omega)

/-- **Theorem 1.1 (`CM` spectrum)**: Exact `<yes, no, yes, no, YES>` spectrum of `G_8^+`
under common monotone (`CM`) valuations. -/
theorem G8_exact_spectrum_CM :
    YesEF1Outer G8 (CMClass G8) 1 ∧
    NoPlainEF1  G8 (CMClass G8) 2 ∧
    YesEF1Outer G8 (CMClass G8) 3 ∧
    NoPlainEF1  G8 (CMClass G8) 4 ∧
    (∀ n, 5 ≤ n → YesEF1Outer G8 (CMClass G8) n) :=
  ⟨G8_n1_yes_AM.mono_class (cm_subset_am G8 1),
   G8_n2_no_CA.mono_class (ca_subset_cm G8 2),
   G8_n3_yes_CM,
   G8_n4_no_CA.mono_class (ca_subset_cm G8 4),
   fun n hn => (G8_ge5_yes_AM n hn).mono_class (cm_subset_am G8 n)⟩

/-- **Theorem 1.1 (`CA` spectrum)**: Exact `<yes, no, yes, no, YES>` spectrum of `G_8^+`
under common additive (`CA`) valuations. -/
theorem G8_exact_spectrum_CA :
    YesEF1Outer G8 (CAClass G8) 1 ∧
    NoPlainEF1  G8 (CAClass G8) 2 ∧
    YesEF1Outer G8 (CAClass G8) 3 ∧
    NoPlainEF1  G8 (CAClass G8) 4 ∧
    (∀ n, 5 ≤ n → YesEF1Outer G8 (CAClass G8) n) :=
  ⟨G8_exact_spectrum_CM.1.mono_class (ca_subset_cm G8 1),
   G8_n2_no_CA,
   G8_n3_yes_CM.mono_class (ca_subset_cm G8 3),
   G8_n4_no_CA,
   fun n hn => (G8_exact_spectrum_CM.2.2.2.2 n hn).mono_class (ca_subset_cm G8 n)⟩

/-- **Corollary 1.2 (Disproof of Chen and Zwicker, AAMAS 2024, Conjecture 1)**:
There exists a finite connected graph (`G_8^+`) whose existence spectrum is NOT unimodal
under both common additive (`CA`) and common monotone (`CM`) valuations, and under both
`EF1_outer` and plain `EF1`. -/
theorem chen_zwicker_conjecture1_false :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Connected ∧
      ¬ IsUnimodal (YesEF1Outer G (CAClass G)) ∧
      ¬ IsUnimodal (YesEF1Outer G (CMClass G)) ∧
      ¬ IsUnimodal (YesPlainEF1 G (CAClass G)) ∧
      ¬ IsUnimodal (YesPlainEF1 G (CMClass G)) := by
  refine ⟨V8, inferInstance, inferInstance, G8, G8_connected, ?_, ?_, ?_, ?_⟩
  · exact not_isUnimodal_of_oscillation
      G8_exact_spectrum_CA.2.1.not_yesEF1Outer
      G8_exact_spectrum_CA.2.2.1
      G8_exact_spectrum_CA.2.2.2.1.not_yesEF1Outer
  · exact not_isUnimodal_of_oscillation
      G8_exact_spectrum_CM.2.1.not_yesEF1Outer
      G8_exact_spectrum_CM.2.2.1
      G8_exact_spectrum_CM.2.2.2.1.not_yesEF1Outer
  · exact not_isUnimodal_of_oscillation
      G8_exact_spectrum_CA.2.1.not_yesPlainEF1
      G8_exact_spectrum_CA.2.2.1.toPlainEF1
      G8_exact_spectrum_CA.2.2.2.1.not_yesPlainEF1
  · exact not_isUnimodal_of_oscillation
      G8_exact_spectrum_CM.2.1.not_yesPlainEF1
      G8_exact_spectrum_CM.2.2.1.toPlainEF1
      G8_exact_spectrum_CM.2.2.2.1.not_yesPlainEF1

/-! ## Concrete Non-Vacuity Control Theorems -/

/-- Control 1: Structural non-degeneracy of `G_8^+`, `IsConnected`, and `IsOuter`. -/
theorem G8_control_structure :
    Fintype.card V8 = 8 ∧
    G8.edgeFinset.card = 12 ∧
    G8.Connected ∧
    ¬ IsConnected G8 {V8.u, V8.v} ∧
    IsOuter G8 {V8.a, V8.la} V8.a ∧
    ¬ IsOuter G8 {V8.a, V8.la, V8.u} V8.a := by
  refine ⟨card_V8, card_edgeFinset_G8, G8_connected, ?_, ?_, ?_⟩
  · intro hconn
    have hle := card_le_one_of_disjoint_hubSet hconn (by decide)
    have hc : ({V8.u, V8.v} : Finset V8).card = 2 := by decide
    omega
  · exact isOuter_arm_hub 0
  · rintro ⟨_, hconn⟩
    have herase : ({V8.a, V8.la, V8.u} : Finset V8).erase V8.a = {V8.la, V8.u} := by decide
    rw [herase] at hconn
    have hle := card_le_one_of_disjoint_hubSet hconn (by decide)
    have hc : ({V8.la, V8.u} : Finset V8).card = 2 := by decide
    omega

/-- Control 2: Non-vacuity of `n = 2` allocations on `G_8^+`. The uniform valuation `w4 ≡ 1`
(which fails at `n = 4`) admits an explicit connected `EF1_outer` allocation at `n = 2`,
namely `({a, la, b, lb}, {c, lc, u, v})`. -/
theorem G8_n2_uniform_yes :
    ∃ A : ConnectedAllocation G8 2,
      A.bundle 0 = {.a, .la, .b, .lb} ∧
      A.bundle 1 = {.c, .lc, .u, .v} ∧
      IsEF1Outer (fun _ => MonotoneVal.ofWeights G8 w4 w4_nonneg) A := by
  let B0 : Finset V8 := {.a, .la, .b, .lb}
  let B1 : Finset V8 := {.c, .lc, .u, .v}
  have hc0 : IsConnected G8 B0 := (isConnected_G8_iff B0).mpr (Or.inr (by decide))
  have hc1 : IsConnected G8 B1 := (isConnected_G8_iff B1).mpr (Or.inr (by decide))
  let A : ConnectedAllocation G8 2 :=
    { bundle := fun i => if i = 0 then B0 else B1
      connected := fun i => by fin_cases i <;> simpa using ‹IsConnected G8 _›
      disjoint := fun i j hne => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · decide
        · decide
        · exact absurd rfl hne
      cover := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        cases x
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩ }
  refine ⟨A, rfl, rfl, ?_⟩
  intro i j
  left
  have hval : ∀ k : Fin 2, (MonotoneVal.ofWeights G8 w4 w4_nonneg).val (A.bundle k) = 4 := by
    intro k
    fin_cases k <;> simp [A, B0, B1, MonotoneVal.ofWeights, w4]
  rw [hval i, hval j]

/-- Control 3: Explicit `n = 3` connected `EF1_outer` witness for the `n = 2` counterexample
valuation `w2 = (1, 1, 1, 0, 0, 1, 1, 1)`, showing `({a, la}, {b, lb, v}, {c, lc, u})` is
envy-free (every bundle has weight 2). -/
theorem G8_n3_w2_explicit_yes :
    ∃ A : ConnectedAllocation G8 3,
      A.bundle 0 = {.a, .la} ∧
      A.bundle 1 = {.b, .lb, .v} ∧
      A.bundle 2 = {.c, .lc, .u} ∧
      IsEF1Outer (fun _ => MonotoneVal.ofWeights G8 w2 w2_nonneg) A := by
  let B0 : Finset V8 := {.a, .la}
  let B1 : Finset V8 := {.b, .lb, .v}
  let B2 : Finset V8 := {.c, .lc, .u}
  have hc0 : IsConnected G8 B0 := (isConnected_G8_iff B0).mpr (Or.inr (by decide))
  have hc1 : IsConnected G8 B1 := (isConnected_G8_iff B1).mpr (Or.inr (by decide))
  have hc2 : IsConnected G8 B2 := (isConnected_G8_iff B2).mpr (Or.inr (by decide))
  let A : ConnectedAllocation G8 3 :=
    mkAlloc3 B0 B1 B2 hc0 hc1 hc2 (by decide) (by decide) (by decide) (by decide)
  refine ⟨A, rfl, rfl, rfl, ?_⟩
  intro i j
  left
  have hval : ∀ k : Fin 3, (MonotoneVal.ofWeights G8 w2 w2_nonneg).val (A.bundle k) = 2 := by
    intro k
    fin_cases k <;> simp [A, mkAlloc3, B0, B1, B2, MonotoneVal.ofWeights, w2] <;> norm_num
  rw [hval i, hval j]

/-- Control 4: Satisfiability of `IsUnimodal` on the connected complete graph `K_3 = ⊤`.
Proves that `IsUnimodal` is genuinely inhabited (not vacuously false). -/
theorem K3_unimodal_control :
    let K3 : SimpleGraph (Fin 3) := ⊤
    K3.Connected ∧
    (∀ n : ℕ, 1 ≤ n → YesEF1Outer K3 (AMClass K3) n) ∧
    IsUnimodal (YesEF1Outer K3 (CAClass K3)) ∧
    IsUnimodal (YesEF1Outer K3 (CMClass K3)) ∧
    IsUnimodal (YesPlainEF1 K3 (CAClass K3)) ∧
    IsUnimodal (YesPlainEF1 K3 (CMClass K3)) := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hK3_conn : K3.Connected := by
    refine ⟨fun x y => ?_⟩
    by_cases h : x = y
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable h
  have hall_conn : ∀ S : Finset (Fin 3), IsConnected K3 S := by
    intro S ⟨x, hx⟩ ⟨y, hy⟩
    by_cases h : x = y
    · subst h; exact SimpleGraph.Reachable.refl _
    · have hadj : (K3.induce (S : Set (Fin 3))).Adj ⟨x, hx⟩ ⟨y, hy⟩ := h
      exact hadj.reachable
  have hAM : ∀ n : ℕ, 1 ≤ n → YesEF1Outer K3 (AMClass K3) n := by
    intro n hn prof _
    by_cases h1 : n = 1
    · subst h1
      let A : ConnectedAllocation K3 1 :=
        { bundle := fun _ => Finset.univ
          connected := fun _ => hall_conn _
          disjoint := fun i j hne => absurd (Subsingleton.elim i j) hne
          cover := by ext x; simp }
      refine ⟨A, fun i j => ?_⟩
      have hij : i = j := Subsingleton.elim i j
      subst hij
      exact Or.inl le_rfl
    · by_cases h2 : n = 2
      · subst h2
        obtain ⟨x₁, _, hx₁_max⟩ :=
          Finset.exists_max_image (Finset.univ : Finset (Fin 3))
            (fun x => (prof 1).val {x}) ⟨0, Finset.mem_univ 0⟩
        have herase_card : (Finset.univ.erase x₁).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_fin]
        obtain ⟨y, z, hyz, hyz_eq⟩ := Finset.card_eq_two.mp herase_card
        let A : ConnectedAllocation K3 2 :=
          { bundle := fun i => if i = 0 then Finset.univ.erase x₁ else {x₁}
            connected := fun _ => hall_conn _
            disjoint := fun i j hne => by
              fin_cases i <;> fin_cases j
              · exact absurd rfl hne
              · simp [Finset.disjoint_singleton_right]
              · simp [Finset.disjoint_singleton_left]
              · exact absurd rfl hne
            cover := by
              ext w
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
              by_cases hw : w = x₁
              · exact ⟨1, by simp [hw]⟩
              · exact ⟨0, by simp [hw]⟩ }
        refine ⟨A, fun i j => ?_⟩
        fin_cases j
        · -- Envying bundle 0 = `univ.erase x₁ = {y, z}`
          fin_cases i
          · exact Or.inl le_rfl
          · right
            refine ⟨y, ⟨by change y ∈ Finset.univ.erase x₁; rw [hyz_eq]; simp, hall_conn _⟩, ?_⟩
            have her : (Finset.univ.erase x₁).erase y = {z} := by
              rw [hyz_eq]
              ext w
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hne, rfl | rfl⟩
                · exact absurd rfl hne
                · rfl
              · rintro rfl
                exact ⟨hyz.symm, Or.inr rfl⟩
            change (prof 1).val ((Finset.univ.erase x₁).erase y) ≤ (prof 1).val {x₁}
            rw [her]
            exact hx₁_max z (Finset.mem_univ z)
        · -- Envying bundle 1 = `{x₁}`
          right
          refine ⟨x₁, isOuter_singleton K3 x₁, ?_⟩
          change (prof i).val (({x₁} : Finset (Fin 3)).erase x₁) ≤ (prof i).val (A.bundle i)
          rw [Finset.erase_singleton, (prof i).val_empty]
          exact (prof i).val_nonneg _ (A.connected i)
      · -- `n ≥ 3`: assign singletons to `0, 1, 2` and `∅` to `3..n-1`
        let B : Fin n → Finset (Fin 3) := fun i =>
          if h : i.val < 3 then {⟨i.val, h⟩} else ∅
        let A : ConnectedAllocation K3 n :=
          { bundle := B
            connected := fun _ => hall_conn _
            disjoint := fun i j hij => by
              simp only [B]
              split_ifs with hi hj
              · refine Finset.disjoint_singleton.mpr fun heq => hij ?_
                exact Fin.ext (Fin.mk.inj heq)
              · exact Finset.disjoint_empty_right _
              · exact Finset.disjoint_empty_left _
              · exact Finset.disjoint_empty_left _
            cover := by
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
              refine ⟨⟨x.val, by omega⟩, ?_⟩
              simp [B, x.isLt] }
        refine ⟨A, fun i j => ?_⟩
        by_cases hj : j.val < 3
        · right
          let x : Fin 3 := ⟨j.val, hj⟩
          have hBj : A.bundle j = {x} := by simp [A, B, hj, x]
          rw [hBj]
          refine ⟨x, isOuter_singleton K3 x, ?_⟩
          rw [Finset.erase_singleton, (prof i).val_empty]
          exact (prof i).val_nonneg _ (A.connected i)
        · left
          have hBj : A.bundle j = ∅ := by simp [A, B, hj]
          rw [hBj, (prof i).val_empty]
          exact (prof i).val_nonneg _ (A.connected i)
  have hunimodal_of_all : ∀ {P : ℕ → Prop}, (∀ n, 1 ≤ n → P n) → IsUnimodal P := by
    intro P hP
    exact ⟨1, 1, le_rfl, le_rfl, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, hP⟩
  refine ⟨hK3_conn, hAM, ?_, ?_, ?_, ?_⟩
  · exact hunimodal_of_all fun n hn =>
      (hAM n hn).mono_class ((ca_subset_cm K3 n).trans (cm_subset_am K3 n))
  · exact hunimodal_of_all fun n hn =>
      (hAM n hn).mono_class (cm_subset_am K3 n)
  · exact hunimodal_of_all fun n hn =>
      ((hAM n hn).mono_class ((ca_subset_cm K3 n).trans (cm_subset_am K3 n))).toPlainEF1
  · exact hunimodal_of_all fun n hn =>
      ((hAM n hn).mono_class (cm_subset_am K3 n)).toPlainEF1

end ChenZwickerEF1
