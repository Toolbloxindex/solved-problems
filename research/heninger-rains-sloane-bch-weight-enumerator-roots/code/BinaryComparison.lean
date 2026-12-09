import BCHStatement
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.FinCases

/-! The orbit comparison for Boolean functions that factor through
low-dimensional linear quotients. -/

namespace BCHWeightRoots

section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

@[instance_reducible]
def translateAction : AddAction V (V → ZMod 2) where
  vadd a c := fun x => c (x + a)
  zero_vadd c := by
    funext x
    change c (x + 0) = c x
    rw [add_zero]
  add_vadd a b c := by
    funext x
    change c (x + (a + b)) = c ((x + a) + b)
    rw [add_assoc]

/-- The subspace of translations fixing a binary word. -/
def periodSpace (c : V → ZMod 2) : Submodule (ZMod 2) V where
  carrier := {a | ∀ x, c (x + a) = c x}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    intro x
    change c (x + (a + b)) = c x
    rw [← add_assoc, hb (x + a), ha x]
  smul_mem' a v hv := by
    fin_cases a
    · change ∀ x, c (x + (0 : ZMod 2) • v) = c x
      simp
    · change ∀ x, c (x + (1 : ZMod 2) • v) = c x
      change ∀ x, c (x + v) = c x at hv
      simpa only [one_smul] using hv

theorem factorsThrough_periodSpace (c : V → ZMod 2) :
    ∃ c' : (V ⧸ periodSpace c) → ZMod 2, ∀ x, c' ((periodSpace c).mkQ x) = c x := by
  have hc : c.FactorsThrough (periodSpace c).mkQ := by
    intro a b hab
    have h := (Submodule.Quotient.eq' (periodSpace c)).mp hab
    have eq := h a
    simpa [add_assoc] using eq.symm
  exact ⟨Function.extend (periodSpace c).mkQ c 0, hc.extend_apply _⟩

omit [Module (ZMod 2) V] in
theorem hammingWeight_translate [Fintype V] (a : V) (c : V → ZMod 2) :
    hammingWeight (fun x => c (x + a)) = hammingWeight c := by
  classical
  unfold hammingWeight
  exact Finset.card_equiv (Equiv.addRight a) (by intro x; simp)

variable [Fintype V] [Module.Finite (ZMod 2) V]

/-- A class containing the pullbacks of all words on quotients of dimension
at most `r` determines the weights of any translation-stable extension
modulo `2^(r+1)`. -/
theorem binary_weight_classes_modEq
    (A B : Set (V → ZMod 2)) (r w : ℕ)
    (hBA : B ⊆ A)
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hB : ∀ a c, c ∈ B → (fun x => c (x + a)) ∈ B)
    (hQ : ∀ S : Submodule (ZMod 2) V, Module.finrank (ZMod 2) (V ⧸ S) ≤ r →
      ∀ c' : (V ⧸ S) → ZMod 2, (fun x => c' (S.mkQ x)) ∈ B) :
    Nat.ModEq (2 ^ (r + 1)) (Nat.card {c : V → ZMod 2 // c ∈ B ∧ hammingWeight c = w})
      (Nat.card {c : V → ZMod 2 // c ∈ A ∧ hammingWeight c = w}) := by
  classical
  let : AddAction V (V → ZMod 2) := translateAction
  have hcard : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  apply weight_classes_modEq hcard (· ∈ A) (· ∈ B) hammingWeight w
    (fun _ hx => hBA hx) hA hB hammingWeight_translate
  intro c _ hcB
  let S := periodSpace c
  have hs : r < Module.finrank (ZMod 2) (V ⧸ S) := by
    by_contra! h
    obtain ⟨g, hg⟩ := factorsThrough_periodSpace c
    apply hcB
    convert hQ S h g using 1
    exact (funext hg).symm
  have hdim := Submodule.finrank_quotient_add_finrank S
  refine ⟨Module.finrank (ZMod 2) S, by omega, ?_⟩
  have e : AddAction.stabilizer V c ≃ S :=
    Equiv.subtypeEquivRight fun a => by
      rw [AddAction.mem_stabilizer_iff]
      exact funext_iff
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_eq_fintype_card, ZMod.card]

/-- Degree-bounded binary functions, presented as the span of products of
at most `r` affine linear forms. -/
def reedMuller (r : ℕ) : Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) { c | ∃ d ≤ r,
    ∃ (l : Fin d → (V →ₗ[ZMod 2] ZMod 2)) (b : Fin d → ZMod 2),
      c = fun x => ∏ i, (l i x + b i) }

omit [Fintype V] [Module.Finite (ZMod 2) V] in
theorem translate_mem_reedMuller {r : ℕ} (a : V) {c : V → ZMod 2}
    (hc : c ∈ reedMuller r) : (fun x => c (x + a)) ∈ reedMuller r := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨d, hd, l, b, rfl⟩ := hc
    apply Submodule.subset_span
    refine ⟨d, hd, l, (fun i => l i a + b i), ?_⟩
    funext x
    simp [map_add, add_assoc]
  | zero => exact (reedMuller r).zero_mem
  | add c d _ _ hc hd => exact (reedMuller r).add_mem hc hd
  | smul b c _ hc => exact (reedMuller r).smul_mem b hc

private theorem bit_affine_indicator (a b : ZMod 2) :
    a + (1 + b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

theorem pullback_mem_reedMuller {r : ℕ} (S : Submodule (ZMod 2) V)
    (hS : Module.finrank (ZMod 2) (V ⧸ S) ≤ r) (g : (V ⧸ S) → ZMod 2) :
    (fun x => g (S.mkQ x)) ∈ reedMuller r := by
  classical
  let : Fintype (V ⧸ S) := Fintype.ofFinite _
  let d := Module.finrank (ZMod 2) (V ⧸ S)
  let e := (Module.finBasis (ZMod 2) (V ⧸ S)).equivFun
  let l (i : Fin d) : V →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj i).comp (e.toLinearMap.comp S.mkQ)
  let δ (z : V ⧸ S) (x : V) : ZMod 2 :=
    ∏ i, (l i x + (1 + e z i))
  have hδ (z : V ⧸ S) (x : V) : δ z x = if z = S.mkQ x then 1 else 0 := by
    by_cases hz : z = S.mkQ x
    · simp [δ, l, bit_affine_indicator, hz]
    · have hne : e (S.mkQ x) ≠ e z := fun h => hz (e.injective h).symm
      have h := not_forall.mp (mt funext hne)
      obtain ⟨i, hi⟩ := h
      rw [if_neg hz]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [l, bit_affine_indicator, hi]
  have hg : (fun x => g (S.mkQ x)) = ∑ z : V ⧸ S, g z • δ z := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, hδ, smul_eq_mul]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [hg]
  apply Submodule.sum_mem
  intro z _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨d, hS, l, fun i => 1 + e z i, rfl⟩

/-- The comparison with a Reed–Muller subcode in Theorem 2 of the result
note, coefficient by coefficient. -/
theorem reedMuller_weight_classes_modEq
    (A : Set (V → ZMod 2)) (r w : ℕ)
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ reedMuller r, c ∈ A) :
    Nat.ModEq (2 ^ (r + 1))
      (Nat.card {c : V → ZMod 2 // c ∈ reedMuller r ∧ hammingWeight c = w})
      (Nat.card {c : V → ZMod 2 // c ∈ A ∧ hammingWeight c = w}) :=
  binary_weight_classes_modEq A {c | c ∈ reedMuller r} r w (fun c hc => hr c hc) hA
    (fun a _ hc => translate_mem_reedMuller a hc) pullback_mem_reedMuller

/-- A root certificate for the Reed–Muller baseline lifts to any
translation-invariant set of words containing it. -/
theorem integral_root_of_reedMuller_baseline (A : Set (V → ZMod 2))
    (r : ℕ) (g : PowerSeries ℤ) (hg : PowerSeries.constantCoeff g = 1)
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ reedMuller r, c ∈ A)
    (hbase : ∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries {c : V → ZMod 2 | c ∈ reedMuller r} - g ^ (2 ^ r))) :
    ∃ G : PowerSeries ℤ, PowerSeries.constantCoeff G = 1 ∧
      G ^ (2 ^ r) = weightSeries A := by
  apply power_of_two_root_of_coeff_congruence r _ g
    (weightSeries_constantCoeff A (hr 0 (Submodule.zero_mem _))) hg
  intro w
  have hdiff := (Nat.modEq_iff_dvd.mp (reedMuller_weight_classes_modEq A r w hA hr))
  rw [Nat.cast_pow, Nat.cast_ofNat] at hdiff
  let a : ℤ := Nat.card {c : V → ZMod 2 // c ∈ A ∧ hammingWeight c = w}
  let b : ℤ := Nat.card {c : V → ZMod 2 // c ∈ reedMuller r ∧ hammingWeight c = w}
  let z := PowerSeries.coeff w (g ^ (2 ^ r))
  have hb := hbase w
  simp only [map_sub, weightSeries, PowerSeries.coeff_mk] at hb ⊢
  change _ ∣ a - b at hdiff
  change _ ∣ b - z at hb
  change _ ∣ a - z
  simpa only [sub_add_sub_cancel] using dvd_add hdiff hb


end

#print axioms factorsThrough_periodSpace
#print axioms reedMuller_weight_classes_modEq
#print axioms integral_root_of_reedMuller_baseline

end BCHWeightRoots
