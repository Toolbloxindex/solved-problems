import VinzantDeltaMatroids

/-!
# Axiom Audit & Non-Vacuity Verification

This standalone audit script verifies:
1. Exact `#print axioms` for every core definition, lemma, theorem, and corollary in
   `VinzantDeltaMatroids` — all must depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. Non-vacuity of hypotheses via concrete instantiations of Theorem 1, Corollary 2(1), and
   Corollary 3.
-/

#print axioms VinzantDeltaMatroids.rank_le_one_iff_two_by_two_minors_eq_zero
#print axioms VinzantDeltaMatroids.det_one_sub_proj_add_proj_mul
#print axioms VinzantDeltaMatroids.lemma4_principalMinor
#print axioms VinzantDeltaMatroids.lemma4_defect_congruence
#print axioms VinzantDeltaMatroids.lemma4_rank_le_one
#print axioms VinzantDeltaMatroids.lemma5_entries_integral
#print axioms VinzantDeltaMatroids.lemma5_residue_rank_le_one
#print axioms VinzantDeltaMatroids.lemma5_residue_minor_ne_zero_iff
#print axioms VinzantDeltaMatroids.lemma6_residue_exchange
#print axioms VinzantDeltaMatroids.gaussVal
#print axioms VinzantDeltaMatroids.gaussVal_embed
#print axioms VinzantDeltaMatroids.gaussVal_var
#print axioms VinzantDeltaMatroids.gaussInvolution_involutive
#print axioms VinzantDeltaMatroids.gaussVal_comp_gaussInvolution
#print axioms VinzantDeltaMatroids.theorem1_rank_le_one_valuated_delta_matroid
#print axioms VinzantDeltaMatroids.corollary2_part1_conj_6_14
#print axioms VinzantDeltaMatroids.corollary2_part2_conj_6_17
#print axioms VinzantDeltaMatroids.corollary2_part2_conj_6_17_artinSchreier
#print axioms VinzantDeltaMatroids.wittHermitianForm_hermitian
#print axioms VinzantDeltaMatroids.wittHermitianForm_nondegenerate
#print axioms VinzantDeltaMatroids.corollary3_odd_hermitian_isotropic_FE
#print axioms VinzantDeltaMatroids.corollary3_conj_7_3_odd_hermitian_isotropic
#print axioms VinzantDeltaMatroids.corollary3_conj_7_3_any_col_order

section NonVacuity

open VinzantDeltaMatroids

noncomputable def trivialAddVal (K : Type*) [Field K] [DecidableEq K] :
    AddValuation K (WithTop ℝ) :=
  AddValuation.of (fun x => if x = 0 then (⊤ : WithTop ℝ) else 0)
    (by simp)
    (by simp)
    (fun x y => by
      by_cases hx : x = 0
      · subst hx; simp
      · by_cases hy : y = 0
        · subst hy; simp
        · by_cases hxy : x + y = 0 <;> simp [hx, hy, hxy])
    (fun x y => by
      by_cases hx : x = 0
      · subst hx; simp
      · by_cases hy : y = 0
        · subst hy; simp
        · simp [hx, hy])

/-- Non-vacuity witness for Theorem 1 (`n = 2`, `A = !![1, 1; -1, 0]` over `ℚ`). -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; -1, 0]
    IsValuatedDeltaMatroid (principalMinorVal (trivialAddVal ℚ) A) := by
  intro A
  apply theorem1_rank_le_one_valuated_delta_matroid (trivialAddVal ℚ) (RingEquiv.refl ℚ)
    (fun _ => rfl) (fun _ => rfl) A
  rw [rank_le_one_iff_two_by_two_minors_eq_zero]
  intro i₁ i₂ j₁ j₂
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [A, conjTransposeσ]

/-- Non-vacuity witness for Corollary 2(1) / Conjecture 6.14 (`B` skew, `C` rank-1 symmetric). -/
example :
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
    let C : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
    IsValuatedDeltaMatroid (principalMinorVal (trivialAddVal ℚ) (B + C)) := by
  intro B C
  apply corollary2_part1_conj_6_14 (trivialAddVal ℚ) (RingEquiv.refl ℚ)
    (fun _ => rfl) (fun _ => rfl) B C
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B, conjTransposeσ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C, conjTransposeσ]
  · rw [rank_le_one_iff_two_by_two_minors_eq_zero]
    intro i₁ i₂ j₁ j₂
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [C]

/-- Non-vacuity witness for Corollary 3 / Conjecture 7.3 (`n = 1`, `V = ℚ^3`, `α = 1`,
`L = span {e_0}` maximal isotropic). -/
example :
    let e0 : WittCoord 1 → ℚ := Pi.single (xCoord (0 : Fin 1)) 1
    let L : Submodule ℚ (WittCoord 1 → ℚ) := Submodule.span ℚ {e0}
    ∃ B : Module.Basis (Fin 1) ℚ L,
      IsValuatedDeltaMatroid (fun S : Finset (Fin 1) =>
        (trivialAddVal ℚ) (transversalMatrixEF B S).det) := by
  intro e0 L
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congrFun h (xCoord (0 : Fin 1))
    simp [e0] at this
  have hli : LinearIndependent ℚ (fun _ : Fin 1 => (⟨e0, Submodule.subset_span (Set.mem_singleton e0)⟩ : L)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h1 : (c 0 • e0) (xCoord (0 : Fin 1)) = 0 := by
      have := congrArg (fun v : L => (v : WittCoord 1 → ℚ) (xCoord (0 : Fin 1))) hc
      simpa [Fin.sum_univ_one] using this
    simpa [e0] using h1
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range fun _ : Fin 1 =>
      (⟨e0, Submodule.subset_span (Set.mem_singleton e0)⟩ : L)) := by
    intro v _
    rcases Submodule.mem_span_singleton.mp v.2 with ⟨a, ha⟩
    have hv : v = a • (⟨e0, Submodule.subset_span (Set.mem_singleton e0)⟩ : L) :=
      Subtype.ext ha.symm
    rw [hv]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
  let B : Module.Basis (Fin 1) ℚ L := Module.Basis.mk hli hsp
  refine ⟨B, corollary3_conj_7_3_odd_hermitian_isotropic (trivialAddVal ℚ) (RingEquiv.refl ℚ)
    (fun _ => rfl) (fun _ => rfl) 1 one_ne_zero L ?_ B⟩
  intro v hv w hw
  rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨b, rfl⟩
  simp [wittHermitianForm, e0, xCoord, yCoord, zCoord]

/-- Minimal concrete model of `𝔽_4 = 𝔽_2[ω] / (ω^2 + ω + 1)` as `Bool × Bool` (`(a, b) ↦ a + b ω`)
to witness non-vacuity of Corollary 2(2) / Conjecture 6.17 in characteristic `2` with nontrivial
involution `σ(ω) = ω + 1`. -/
structure F4 where
  a : Bool
  b : Bool
deriving DecidableEq

namespace F4

def zero : F4 := ⟨false, false⟩
def one : F4 := ⟨true, false⟩
def omega : F4 := ⟨false, true⟩
def add (x y : F4) : F4 := ⟨xor x.a y.a, xor x.b y.b⟩
def mul (x y : F4) : F4 :=
  ⟨xor (x.a && y.a) (x.b && y.b), xor (xor (x.a && y.b) (x.b && y.a)) (x.b && y.b)⟩
def inv (x : F4) : F4 :=
  match x.a, x.b with
  | false, false => ⟨false, false⟩
  | true, false => ⟨true, false⟩
  | false, true => ⟨true, true⟩
  | true, true => ⟨false, true⟩
def frob (x : F4) : F4 := ⟨xor x.a x.b, x.b⟩

instance : Zero F4 := ⟨zero⟩
instance : One F4 := ⟨one⟩
instance : Add F4 := ⟨add⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Inv F4 := ⟨inv⟩

instance : CommRing F4 where
  add_assoc := fun ⟨xa, xb⟩ ⟨ya, yb⟩ ⟨za, zb⟩ => by
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> cases za <;> cases zb <;> rfl
  zero_add := fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl
  add_zero := fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl
  nsmul := nsmulRec
  add_comm := fun ⟨xa, xb⟩ ⟨ya, yb⟩ => by
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> rfl
  zsmul := zsmulRec
  neg_add_cancel := fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl
  sub_eq_add_neg _ _ := rfl
  mul_assoc := fun ⟨xa, xb⟩ ⟨ya, yb⟩ ⟨za, zb⟩ => by
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> cases za <;> cases zb <;> rfl
  one_mul := fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl
  mul_one := fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl
  zero_mul := fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl
  mul_zero := fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl
  left_distrib := fun ⟨xa, xb⟩ ⟨ya, yb⟩ ⟨za, zb⟩ => by
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> cases za <;> cases zb <;> rfl
  right_distrib := fun ⟨xa, xb⟩ ⟨ya, yb⟩ ⟨za, zb⟩ => by
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> cases za <;> cases zb <;> rfl
  mul_comm := fun ⟨xa, xb⟩ ⟨ya, yb⟩ => by
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> rfl

noncomputable instance : Field F4 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel x hx := by
    cases x with | mk xa xb =>
    cases xa <;> cases xb <;> first | exact (hx rfl).elim | rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharP F4 2 where
  cast_eq_zero_iff n := by
    have h2 : (2 : F4) = 0 := rfl
    have hmod : (n : F4) = ((n % 2 : ℕ) : F4) := by
      have hdiv := Nat.div_add_mod n 2
      conv_lhs => rw [← hdiv]
      push_cast
      rw [h2, zero_mul, zero_add]
    rw [hmod, Nat.dvd_iff_mod_eq_zero]
    have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
    interval_cases (n % 2) <;> simp

def frobEquiv : F4 ≃+* F4 where
  toFun := frob
  invFun := frob
  left_inv := fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl
  right_inv := fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl
  map_mul' := fun ⟨xa, xb⟩ ⟨ya, yb⟩ => by
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> rfl
  map_add' := fun ⟨xa, xb⟩ ⟨ya, yb⟩ => by
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> rfl

lemma frob_involutive : Function.Involutive frobEquiv :=
  fun ⟨xa, xb⟩ => by cases xa <;> cases xb <;> rfl

lemma frob_omega : frobEquiv omega = omega + 1 := rfl

end F4

/-- Non-vacuity witness for Corollary 2(2) / Conjecture 6.17 (verbatim Artin–Schreier form in
characteristic `2` over `𝔽_4` with nontrivial involution `σ(ω) = ω + 1`, `B = !![0, 1; 1, 0]`,
`C = !![1, 0; 0, 0]`). -/
example :
    let B : Matrix (Fin 2) (Fin 2) F4 := !![0, 1; 1, 0]
    let C : Matrix (Fin 2) (Fin 2) F4 := !![1, 0; 0, 0]
    IsValuatedDeltaMatroid (principalMinorVal (trivialAddVal F4) (B + F4.omega • C)) := by
  intro B C
  apply corollary2_part2_conj_6_17_artinSchreier (trivialAddVal F4) F4.frobEquiv
    F4.frob_involutive (fun x => by cases x with | mk xa xb => cases xa <;> cases xb <;> rfl)
    B C F4.omega
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · apply le_antisymm
    · rw [rank_le_one_iff_two_by_two_minors_eq_zero]
      intro i₁ i₂ j₁ j₂
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> rfl
    · by_contra hlt
      have h0 : C.rank = 0 := by omega
      have hsub : (C.submatrix ![0] ![0]).det ≠ 0 := by
        simp [C]
        decide
      have h1 : (C.submatrix ![0] ![0]).rank = 1 := Matrix.rank_of_det_ne_zero hsub
      have hle := Matrix.rank_submatrix_le C ![0] ![0]
      omega
  · exact F4.frob_omega

end NonVacuity
