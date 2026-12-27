module

public import AhmedShiuCycle.Nullvectors
public import AhmedShiuCycle.MinorFactorization

/-!
# Explicit Positive Witness, Zariski-Openness, and Complete Dichotomy (Theorem 1.1)

This module proves:
- `posWitnessZ`: explicit strictly positive integer witness on `H_{a,p}` for `Leak = {p}`
  (`2 ≤ p ≤ n`, `a ∈ [p - 1]`).
- `theorem_1_1_a`: complete disproof of Conjecture 4.6 across the entire infinite family
  `Leak = {p}` (`2 ≤ p ≤ n`), establishing `¬ (H_{a,p} ⊆ S_M)`, an explicit strictly positive
  integer point in `H_{a,p} \ S_M`, and a nonempty principal Zariski-open subset of `H_{a,p}`
  disjoint from `S_M`.
- `theorem_1_1_c_of_leakInterlacing` and `theorem_1_1_c`: the exact necessary-and-sufficient
  dichotomy characterizing when Conjecture 4.6 holds (`Leak ∩ [p - 1] ≠ ∅`) across all
  leak-interlacing / generically locally identifiable 1-input, 1-output directed-cycle models.
-/

@[expose] public section

namespace AhmedShiuCycle

open scoped BigOperators Matrix

/-- Explicit strictly positive integer parameter vector `θ^* ∈ H_{a,p} ∩ ℤ_{>0}^{n+1}` for
`Leak = {p}` (`2 ≤ p ≤ n`, `a < p - 1`):
`x_i = i + 2`, `k_{p+1,p} = 1`, `k_{0p} = a + 1`, `z_j = j + 1`. -/
def posWitnessZ (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) (a : Fin n) :
    ParamIdx n {⟨p - 1, by omega⟩} → ℤ
  | Sum.inl i =>
      if i.val + 1 < p then (i.val + 2 : ℤ)
      else if i.val + 1 = p then 1
      else ((i.val + 1 - p : ℕ) : ℤ)
  | Sum.inr _ => (a.val + 1 : ℤ)

theorem posWitnessZ_pos (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) (a : Fin n)
    (c : ParamIdx n {⟨p - 1, by omega⟩}) :
    0 < posWitnessZ n p hp2 hpn a c := by
  cases c with
  | inl i =>
      dsimp [posWitnessZ]
      split_ifs with h1 h2
      · omega
      · omega
      · have : 0 < i.val + 1 - p := by omega
        omega
  | inr l =>
      dsimp [posWitnessZ]
      omega

theorem posWitnessZ_mem_hyperplane (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n)
    (a : Fin n) (ha : a.val + 1 < p) :
    (fun c => (posWitnessZ n p hp2 hpn a c : ℝ)) ∈
      Hyperplane n _ a ⟨⟨p - 1, _⟩, Finset.mem_singleton_self _⟩ := by
  unfold Hyperplane
  simp only [Set.mem_ofPred_eq, posWitnessZ, ha, ↓reduceIte]
  have h1 : ¬ (p - 1 + 1 < p) := by omega
  have h2 : p - 1 + 1 = p := by omega
  simp only [h1, ↓reduceIte]
  simp only [h2, ↓reduceIte]
  push_cast
  ring

theorem posWitnessZ_minor_det_ne_zero (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n)
    (a : Fin n) (ha : a.val + 1 < p) :
    let θ : Param n {⟨p - 1, by omega⟩} := fun c => (posWitnessZ n p hp2 hpn a c : ℝ)
    ((minorSubmatrixPoly n p hp2 hpn).map (MvPolynomial.aeval θ)).det ≠ 0 := by
  intro θ
  let aFin : Fin (p - 1) := ⟨a.val, by omega⟩
  have hH : θ ∈ Hyperplane n _ ⟨aFin.val, by omega⟩
      ⟨⟨p - 1, _⟩, Finset.mem_singleton_self _⟩ :=
    posWitnessZ_mem_hyperplane n p hp2 hpn a ha
  rw [theorem_1_2_b n p hn hp2 hpn aFin θ hH]
  have hx_val : ∀ i : Fin (p - 1), θ (Sum.inl ⟨i.val, by omega⟩) = (i.val + 2 : ℝ) := by
    intro i
    have hi : i.val + 1 < p := by omega
    simp [θ, posWitnessZ, hi]
  have hz_val : ∀ j : Fin (n - p), θ (Sum.inl ⟨p + j.val, by omega⟩) = (j.val + 1 : ℝ) := by
    intro j
    have h1 : ¬ (p + j.val + 1 < p) := by omega
    have h2 : ¬ (p + j.val + 1 = p) := by omega
    have h3 : p + j.val + 1 - p = j.val + 1 := by omega
    simp only [θ, posWitnessZ, h1, h2, ↓reduceIte, h3]
    push_cast
    ring
  have hx_ne : ∀ i : Fin (p - 1), θ (Sum.inl ⟨i.val, by omega⟩) ≠ 0 := fun i => by
    rw [hx_val i]; positivity
  have hz_ne : ∀ j : Fin (n - p), θ (Sum.inl ⟨p + j.val, by omega⟩) ≠ 0 := fun j => by
    rw [hz_val j]; positivity
  have hκ_ne : (∏ i : Fin (p - 1), θ (Sum.inl ⟨i.val, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hx_ne i
  have herase_ne : (∏ i ∈ Finset.univ.erase aFin, θ (Sum.inl ⟨i.val, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hx_ne i
  have hzprod_ne : (∏ j : Fin (n - p), θ (Sum.inl ⟨p + j.val, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hz_ne j
  have hvand_z_ne :
      (∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i,
        (θ (Sum.inl ⟨p + i.val, by omega⟩) - θ (Sum.inl ⟨p + j.val, by omega⟩))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    rw [hz_val i, hz_val j]
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    linarith
  have hvand_x_ne :
      (∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i,
        (θ (Sum.inl ⟨i.val, by omega⟩) - θ (Sum.inl ⟨j.val, by omega⟩))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    rw [hx_val i, hx_val j]
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    linarith
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hzprod_ne) hvand_z_ne) hvand_x_ne
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hκ_ne) herase_ne)

/-- Theorem 1.1(a): Complete disproof for `Leak = {p}` (`2 ≤ p ≤ n`) with explicit strictly
positive integer witness and nonempty principal Zariski-open subset of `H_{a,p}` disjoint
from `SingularLocus`. -/
theorem theorem_1_1_a (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n)
    (a : Fin n) (ha : a.val + 1 < p) :
    let pFin : Fin n := ⟨p - 1, by omega⟩
    let l : {x : Fin n // x ∈ ({pFin} : Finset (Fin n))} := ⟨pFin, Finset.mem_singleton_self _⟩
    let H := Hyperplane n {pFin} a l
    ¬ (H ⊆ SingularLocus n p {pFin}) ∧
    (∃ (θZ : ParamIdx n {pFin} → ℤ),
      (∀ c, 0 < θZ c) ∧
      (fun c => (θZ c : ℝ)) ∈ H \ SingularLocus n p {pFin}) ∧
    (∃ P : MvPolynomial (ParamIdx n {pFin}) ℝ,
      ({θ ∈ H | MvPolynomial.eval θ P ≠ 0}).Nonempty ∧
      {θ ∈ H | MvPolynomial.eval θ P ≠ 0} ⊆ H \ SingularLocus n p {pFin}) := by
  intro pFin l H
  let P : MvPolynomial (ParamIdx n {pFin}) ℝ :=
    MvPolynomial.map (Int.castRingHom ℝ) (minorSubmatrixPoly n p hp2 hpn).det
  have hP_eval : ∀ θ : Param n {pFin},
      MvPolynomial.eval θ P =
        ((jacobian n p {pFin} θ).submatrix
          (minorRowMap n p hp2 hpn) (minorColEquiv n p hp2 hpn)).det := by
    intro θ
    have hev : MvPolynomial.eval θ P =
        MvPolynomial.aeval θ (minorSubmatrixPoly n p hp2 hpn).det := by
      simp only [P, MvPolynomial.eval_map, MvPolynomial.aeval_def]
      rfl
    rw [hev]
    exact RingHom.map_det (MvPolynomial.aeval (R := ℤ) θ).toRingHom (minorSubmatrixPoly n p hp2 hpn)
  let θZ : ParamIdx n {pFin} → ℤ := posWitnessZ n p hp2 hpn a
  let θ : Param n {pFin} := fun c => (θZ c : ℝ)
  have hθH : θ ∈ H := posWitnessZ_mem_hyperplane n p hp2 hpn a ha
  have hθ_det : MvPolynomial.eval θ P ≠ 0 := by
    rw [hP_eval]
    exact posWitnessZ_minor_det_ne_zero n p hn hp2 hpn a ha
  have hθ_notS : θ ∉ SingularLocus n p {pFin} :=
    not_mem_singularLocus_of_submatrix_det_ne_zero n p {pFin} θ
      (minorRowMap n p hp2 hpn) (minorColEquiv n p hp2 hpn)
      (by rwa [← hP_eval])
  refine ⟨?_, ?_, ?_⟩
  · intro hsub
    exact hθ_notS (hsub hθH)
  · exact ⟨θZ, posWitnessZ_pos n p hp2 hpn a, ⟨hθH, hθ_notS⟩⟩
  · refine ⟨P, ⟨θ, hθH, hθ_det⟩, ?_⟩
    intro θ' ⟨hθ'H, hθ'P⟩
    refine ⟨hθ'H, not_mem_singularLocus_of_submatrix_det_ne_zero n p {pFin} θ'
      (minorRowMap n p hp2 hpn) (minorColEquiv n p hp2 hpn) ?_⟩
    rwa [← hP_eval]

/-- Theorem 1.1(c) (leak-interlacing formulation): Exact necessary-and-sufficient dichotomy for
Conjecture 4.6 under `IsLeakInterlacing`. -/
theorem theorem_1_1_c_of_leakInterlacing (n p : ℕ) (hn : 3 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (Leak : Finset (Fin n))
    (hLI : IsLeakInterlacing n p Leak)
    (hNonempty : (∃ a : Fin n, a.val + 1 < p ∧ a ∉ Leak) ∧
                 (∃ l : Fin n, l ∈ Leak ∧ l.val + 1 ≤ p)) :
    (∀ (a : Fin n) (_ : a.val + 1 < p) (_ : a ∉ Leak)
       (l : {x : Fin n // x ∈ Leak}) (_ : l.1.val + 1 ≤ p),
       Hyperplane n Leak a l ⊆ SingularLocus n p Leak) ↔
    (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty := by
  constructor
  · intro hAll
    by_contra hEmpty
    have hall_ge : ∀ x ∈ Leak, p ≤ x.val + 1 := by
      intro x hx
      by_contra hlt
      exact hEmpty ⟨x, Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hlt⟩⟩
    rcases hNonempty with ⟨⟨a, ha, ha_not⟩, ⟨l₀, hl₀_mem, hl₀_le⟩⟩
    have hp2 : 2 ≤ p := by omega
    have hl₀_ge : p ≤ l₀.val + 1 := hall_ge l₀ hl₀_mem
    let pFin : Fin n := ⟨p - 1, by omega⟩
    have hl₀_eq : l₀ = pFin := Fin.ext (by dsimp [pFin]; omega)
    have hpFin_mem : pFin ∈ Leak := hl₀_eq ▸ hl₀_mem
    have hfilt_eq : Leak.filter (fun i : Fin n => p ≤ i.val + 1) = Leak := by
      rw [Finset.filter_eq_self]
      exact hall_ge
    have hcard_le : Leak.card ≤ 1 := by
      have h := hLI.2.1
      rwa [hfilt_eq] at h
    have hLeak_eq : Leak = {pFin} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hpFin_mem, fun x hx => ?_⟩
      exact Finset.card_le_one.mp hcard_le x hx pFin hpFin_mem
    subst hLeak_eq
    have hsub := hAll a ha ha_not ⟨pFin, Finset.mem_singleton_self pFin⟩ (by dsimp [pFin]; omega)
    exact (theorem_1_1_a n p hn hp2 hpn a ha).1 hsub
  · intro hUp a ha ha_not l hl
    exact theorem_1_1_b n p hn hp1 hpn Leak hUp a ha ha_not l hl

/-- Theorem 1.1(c): Exact necessary-and-sufficient dichotomy for Conjecture 4.6 under
`GenericallyLocallyIdentifiable`. -/
theorem theorem_1_1_c (n p : ℕ) (hn : 3 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (Leak : Finset (Fin n))
    (hGLI : GenericallyLocallyIdentifiable n p Leak)
    (hNonempty : (∃ a : Fin n, a.val + 1 < p ∧ a ∉ Leak) ∧
                 (∃ l : Fin n, l ∈ Leak ∧ l.val + 1 ≤ p)) :
    (∀ (a : Fin n) (_ : a.val + 1 < p) (_ : a ∉ Leak)
       (l : {x : Fin n // x ∈ Leak}) (_ : l.1.val + 1 ≤ p),
       Hyperplane n Leak a l ⊆ SingularLocus n p Leak) ↔
    (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty :=
  theorem_1_1_c_of_leakInterlacing n p hn hp1 hpn Leak
    (genericallyLocallyIdentifiable_imp_isLeakInterlacing (by omega) Leak hGLI) hNonempty

end AhmedShiuCycle
