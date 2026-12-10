import ChenZwickerEF1

/-!
# Independent Axiom, Signature, and Non-Vacuity Audit for `ChenZwickerEF1`

Verifies:
1. `#print axioms` on every major exported theorem across all modules (must depend strictly
   on standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`).
2. Verbatim type-signature `example` checks on all headline theorems (`G8_exact_spectrum`,
   `G8_exact_spectrum_CA`, `G8_exact_spectrum_CM`, `chen_zwicker_conjecture1_false`).
3. Concrete non-vacuity and witness checks (`G8_control_structure`, `G8_n2_uniform_yes`,
   `G8_n3_w2_explicit_yes`, `K3_unimodal_control`, `G8_n2_w2_not_EF1`, `G8_n4_w4_not_EF1`).
-/

namespace ChenZwickerEF1.Audit

-- ============================================================================
-- 1. Kernel Axiom Audit Across All Major Exported Theorems
-- ============================================================================

-- Main headline theorems
#print axioms ChenZwickerEF1.G8_exact_spectrum
#print axioms ChenZwickerEF1.G8_exact_spectrum_CA
#print axioms ChenZwickerEF1.G8_exact_spectrum_CM
#print axioms ChenZwickerEF1.chen_zwicker_conjecture1_false
#print axioms ChenZwickerEF1.G8_ge5_yes_AM

-- Non-vacuity control theorems
#print axioms ChenZwickerEF1.G8_control_structure
#print axioms ChenZwickerEF1.G8_n2_uniform_yes
#print axioms ChenZwickerEF1.G8_n3_w2_explicit_yes
#print axioms ChenZwickerEF1.K3_unimodal_control

-- Graph G_8^+ structure and unified Hall dichotomies
#print axioms ChenZwickerEF1.card_V8
#print axioms ChenZwickerEF1.card_edgeFinset_G8
#print axioms ChenZwickerEF1.G8_connected
#print axioms ChenZwickerEF1.isConnected_G8_iff
#print axioms ChenZwickerEF1.exists_arm_matching
#print axioms ChenZwickerEF1.hall1_dichotomy
#print axioms ChenZwickerEF1.hall2_adj_pair
#print axioms ChenZwickerEF1.hall2_dichotomy
#print axioms ChenZwickerEF1.hall_n6_dichotomy

-- Individual spectrum regimes and core dominance machinery
#print axioms ChenZwickerEF1.G8_n1_yes_AM
#print axioms ChenZwickerEF1.G8_n2_w2_not_EF1
#print axioms ChenZwickerEF1.G8_n2_no_CA
#print axioms ChenZwickerEF1.G8_n3_yes_CM
#print axioms ChenZwickerEF1.G8_n4_w4_not_EF1
#print axioms ChenZwickerEF1.G8_n4_no_CA
#print axioms ChenZwickerEF1.meta_item_dominance
#print axioms ChenZwickerEF1.sd_attach_allocation
#print axioms ChenZwickerEF1.G8_n5_yes_AM
#print axioms ChenZwickerEF1.G8_n6_yes_AM
#print axioms ChenZwickerEF1.G8_n7_yes_AM
#print axioms ChenZwickerEF1.G8_nge8_yes_AM
#print axioms ChenZwickerEF1.G8_tail_yes_AM

-- ============================================================================
-- 2. Explicit Verbatim Signature Checks
-- ============================================================================

/-- Check exact signature of `G8_exact_spectrum`. -/
example :
    YesEF1Outer G8 (AMClass G8) 1 ∧
    NoPlainEF1  G8 (CAClass G8) 2 ∧
    YesEF1Outer G8 (CMClass G8) 3 ∧
    NoPlainEF1  G8 (CAClass G8) 4 ∧
    YesEF1Outer G8 (AMClass G8) 5 ∧
    (∀ n, 6 ≤ n → YesEF1Outer G8 (AMClass G8) n) :=
  G8_exact_spectrum

/-- Check exact signature of `G8_exact_spectrum_CA`. -/
example :
    YesEF1Outer G8 (CAClass G8) 1 ∧
    NoPlainEF1  G8 (CAClass G8) 2 ∧
    YesEF1Outer G8 (CAClass G8) 3 ∧
    NoPlainEF1  G8 (CAClass G8) 4 ∧
    (∀ n, 5 ≤ n → YesEF1Outer G8 (CAClass G8) n) :=
  G8_exact_spectrum_CA

/-- Check exact signature of `G8_exact_spectrum_CM`. -/
example :
    YesEF1Outer G8 (CMClass G8) 1 ∧
    NoPlainEF1  G8 (CMClass G8) 2 ∧
    YesEF1Outer G8 (CMClass G8) 3 ∧
    NoPlainEF1  G8 (CMClass G8) 4 ∧
    (∀ n, 5 ≤ n → YesEF1Outer G8 (CMClass G8) n) :=
  G8_exact_spectrum_CM

/-- Check exact expanded signature of `chen_zwicker_conjecture1_false`. -/
example :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Connected ∧
      ¬ IsUnimodal (YesEF1Outer G (CAClass G)) ∧
      ¬ IsUnimodal (YesEF1Outer G (CMClass G)) ∧
      ¬ IsUnimodal (fun n => ∀ prof ∈ CAClass G n, ∃ A : ConnectedAllocation G n, IsEF1 prof A) ∧
      ¬ IsUnimodal (fun n => ∀ prof ∈ CMClass G n, ∃ A : ConnectedAllocation G n, IsEF1 prof A) :=
  chen_zwicker_conjecture1_false

-- ============================================================================
-- 3. Concrete Non-Vacuity and Counterexample Witness Checks
-- ============================================================================

/-- Check exact order 8, size 12, connectivity, and non-degeneracy of `IsConnected`/`IsOuter`. -/
example :
    Fintype.card V8 = 8 ∧
    G8.edgeFinset.card = 12 ∧
    G8.Connected ∧
    ¬ IsConnected G8 {V8.u, V8.v} ∧
    IsOuter G8 {V8.a, V8.la} V8.a ∧
    ¬ IsOuter G8 {V8.a, V8.la, V8.u} V8.a :=
  G8_control_structure

/-- Check concrete `n = 2` counterexample weights `w2` defeat every connected 2-allocation. -/
example (A : ConnectedAllocation G8 2) :
    ¬ IsEF1 (fun _ => MonotoneVal.ofWeights G8 w2 w2_nonneg) A :=
  G8_n2_w2_not_EF1 A

/-- Check concrete `n = 4` uniform weights `w4` defeat every connected 4-allocation. -/
example (A : ConnectedAllocation G8 4) :
    ¬ IsEF1 (fun _ => MonotoneVal.ofWeights G8 w4 w4_nonneg) A :=
  G8_n4_w4_not_EF1 A

/-- Check non-vacuity of `n = 2` connected allocations under uniform weights `w4`. -/
example :
    ∃ A : ConnectedAllocation G8 2,
      A.bundle 0 = {.a, .la, .b, .lb} ∧
      A.bundle 1 = {.c, .lc, .u, .v} ∧
      IsEF1Outer (fun _ => MonotoneVal.ofWeights G8 w4 w4_nonneg) A :=
  G8_n2_uniform_yes

/-- Check explicit `n = 3` connected `EF1_outer` allocation for the `n = 2` witness `w2`. -/
example :
    ∃ A : ConnectedAllocation G8 3,
      A.bundle 0 = {.a, .la} ∧
      A.bundle 1 = {.b, .lb, .v} ∧
      A.bundle 2 = {.c, .lc, .u} ∧
      IsEF1Outer (fun _ => MonotoneVal.ofWeights G8 w2 w2_nonneg) A :=
  G8_n3_w2_explicit_yes

/-- Check `IsUnimodal` is genuinely satisfiable on the connected complete graph `K_3`. -/
example :
    let K3 : SimpleGraph (Fin 3) := ⊤
    K3.Connected ∧
    (∀ n : ℕ, 1 ≤ n → YesEF1Outer K3 (AMClass K3) n) ∧
    IsUnimodal (YesEF1Outer K3 (CAClass K3)) ∧
    IsUnimodal (YesEF1Outer K3 (CMClass K3)) ∧
    IsUnimodal (YesPlainEF1 K3 (CAClass K3)) ∧
    IsUnimodal (YesPlainEF1 K3 (CMClass K3)) :=
  K3_unimodal_control

end ChenZwickerEF1.Audit
