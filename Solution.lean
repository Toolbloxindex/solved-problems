module

public import AhmedShiuCycle

/-!
# Singular-Locus Hyperplanes of Directed-Cycle Linear Compartmental Models

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.25068397,
delegating to the `AhmedShiuCycle` library.
-/

@[expose] public section

open AhmedShiuCycle
open scoped BigOperators Matrix

/-- Theorem 1.1(a): Infinite-family disproof of Conjecture 4.6 for `Leak = {p}`. -/
theorem ahmed_shiu_disproof_sole_output_leak (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n)
    (a : Fin n) (ha : a.val + 1 < p) :
    let pFin : Fin n := ⟨p - 1, p_sub_one_lt hp2 hpn⟩
    let l : {x : Fin n // x ∈ ({pFin} : Finset (Fin n))} := ⟨pFin, Finset.mem_singleton_self _⟩
    let H := Hyperplane n {pFin} a l
    ¬ (H ⊆ SingularLocus n p {pFin}) ∧
    (∃ (θZ : ParamIdx n {pFin} → ℤ),
      (∀ c, 0 < θZ c) ∧
      (fun c => (θZ c : ℝ)) ∈ H \ SingularLocus n p {pFin}) ∧
    (∃ P : MvPolynomial (ParamIdx n {pFin}) ℝ,
      ({θ ∈ H | MvPolynomial.eval θ P ≠ 0}).Nonempty ∧
      {θ ∈ H | MvPolynomial.eval θ P ≠ 0} ⊆ H \ SingularLocus n p {pFin}) :=
  theorem_1_1_a n p hn hp2 hpn a ha

/-- Theorem 1.1(b): Complete affirmative resolution of Conjecture 4.6 when `Leak ∩ [p - 1] ≠ ∅`. -/
theorem ahmed_shiu_affirmative_upstream_leak (n p : ℕ) (hn : 3 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (Leak : Finset (Fin n))
    (hUp : (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty)
    (a : Fin n) (ha : a.val + 1 < p) (ha_not : a ∉ Leak)
    (l : {x : Fin n // x ∈ Leak}) (hl : l.1.val + 1 ≤ p) :
    Hyperplane n Leak a l ⊆ SingularLocus n p Leak :=
  theorem_1_1_b n p hn hp1 hpn Leak hUp a ha ha_not l hl

/-- Theorem 1.1(c): Exact necessary-and-sufficient dichotomy for Conjecture 4.6. -/
theorem ahmed_shiu_complete_dichotomy (n p : ℕ) (hn : 3 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (Leak : Finset (Fin n))
    (hGLI : GenericallyLocallyIdentifiable n p Leak)
    (hNonempty : (∃ a : Fin n, a.val + 1 < p ∧ a ∉ Leak) ∧
                 (∃ l : Fin n, l ∈ Leak ∧ l.val + 1 ≤ p)) :
    (∀ (a : Fin n) (_ : a.val + 1 < p) (_ : a ∉ Leak)
       (l : {x : Fin n // x ∈ Leak}) (_ : l.1.val + 1 ≤ p),
       Hyperplane n Leak a l ⊆ SingularLocus n p Leak) ↔
    (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty :=
  theorem_1_1_c n p hn hp1 hpn Leak hGLI hNonempty

/-- Theorem 1.2(a): Exact signed global `(n + 1) × (n + 1)` Jacobian minor factorization in `ℤ[θ]`. -/
theorem ahmed_shiu_global_minor_factorization (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    let pFin : Fin n := ⟨p - 1, p_sub_one_lt hp2 hpn⟩
    let x : Fin (p - 1) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
      fun i => MvPolynomial.X (Sum.inl ⟨i.val, fin_p_sub_one_lt hpn i⟩)
    let y : MvPolynomial (ParamIdx n {pFin}) ℤ :=
      MvPolynomial.X (Sum.inl pFin) + MvPolynomial.X (Sum.inr ⟨pFin, Finset.mem_singleton_self _⟩)
    let z : Fin (n - p) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
      fun j => MvPolynomial.X (Sum.inl ⟨p + j.val, p_add_fin_lt hpn j⟩)
    (minorSubmatrixPoly n p hp2 hpn).det =
      -(kappaPoly n p {pFin}) ^ (n - p + 1) *
      (∏ j : Fin (n - p), z j) *
      (∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j)) *
      (∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
      minorPolyP (p - 1) x y :=
  theorem_1_2_a n p hn hp2 hpn

/-- Theorem 1.2(c): Irreducibility of `P_m` over `ℂ` and exact singular locus at `p = n`. -/
theorem ahmed_shiu_irreducible_and_singular_locus_p_eq_n :
    (∀ m : ℕ, 2 ≤ m →
      Irreducible (minorPolyP m
        (fun i : Fin m => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Unit) ℂ))
        (MvPolynomial.X (Sum.inr ())))) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n) (θ : Param n {⟨n - 1, n_sub_one_lt hn⟩}),
      let nFin : Fin n := ⟨n - 1, n_sub_one_lt hn⟩
      let x : Fin (n - 1) → ℝ := fun i => θ (Sum.inl ⟨i.val, fin_n_sub_one_lt i⟩)
      let y : ℝ := θ (Sum.inl nFin) + θ (Sum.inr ⟨nFin, Finset.mem_singleton_self _⟩)
      θ ∈ SingularLocus n n {nFin} ↔
        (∏ i : Fin (n - 1), x i) *
        (∏ i : Fin (n - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
        minorPolyP (n - 1) x y = 0) :=
  ⟨fun m hm => theorem_1_2_c_irreducible m hm,
   fun n hn θ => theorem_1_2_c_singularLocus_p_eq_n n hn θ⟩

#print axioms ahmed_shiu_disproof_sole_output_leak
#print axioms ahmed_shiu_affirmative_upstream_leak
#print axioms ahmed_shiu_complete_dichotomy
#print axioms ahmed_shiu_global_minor_factorization
#print axioms ahmed_shiu_irreducible_and_singular_locus_p_eq_n
