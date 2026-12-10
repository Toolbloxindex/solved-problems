# Statement Check: Ahmed et al. (SIAM J. Appl. Dyn. Syst. 25, 2026) Conjecture 4.6

Target: Conjecture 4.6 of Saber Ahmed, Natasha Crepeau, Paul R. Dessauer Jr., Alexis Edozie, Odalys Garcia-Lopez, Tanisha Grimsley, Jordy Lopez Garcia, Viridiana Neri, and Anne Shiu, *"Identifiability of directed-cycle and catenary linear compartmental models"*, *SIAM J. Appl. Dyn. Syst.* **25** (2026), no. 1, 304-350 (`doi:10.1137/25M1728636`, `arXiv:2412.05283v3`, Section 4.1, Conjecture 4.6, p. 24), asserting that for every generically locally identifiable (leak-interlacing) `n`-compartment directed-cycle model (`n ≥ 3`, `In = {1}`, `Out = {p}`), every `a ∈ [p - 1] \ Leak`, and every `l ∈ Leak ∩ [p]`, the singular locus contains `H_{a,l} = {k_{l+1,l} + k_{0l} = k_{a+1,a}}`.

## Verbatim Lean 4 Declarations (`AhmedShiuCycle`, standard axioms only)

```lean
def esymmOf {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R) (k : ℕ) : R := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i
abbrev ParamIdx (n : ℕ) (Leak : Finset (Fin n)) := Fin n ⊕ {l : Fin n // l ∈ Leak}
abbrev Param (n : ℕ) (Leak : Finset (Fin n)) := ParamIdx n Leak → ℝ
abbrev CoeffIdx (n p : ℕ) := Fin n ⊕ Fin (n - p + 1)
noncomputable def coeffMap (n p : ℕ) (Leak : Finset (Fin n)) (θ : Param n Leak) : CoeffIdx n p → ℝ :=
  fun r => MvPolynomial.aeval θ (coeffPoly n p Leak r)
noncomputable def jacobian (n p : ℕ) (Leak : Finset (Fin n)) (θ : Param n Leak) : Matrix (CoeffIdx n p) (ParamIdx n Leak) ℝ :=
  fun r c => MvPolynomial.aeval θ (jacobianPoly n p Leak r c)
def SingularLocus (n p : ℕ) (Leak : Finset (Fin n)) : Set (Param n Leak) := {θ | (jacobian n p Leak θ).rank < Fintype.card (ParamIdx n Leak)}
def GenericallyLocallyIdentifiable (n p : ℕ) (Leak : Finset (Fin n)) : Prop := ∃ θ : Param n Leak, (jacobian n p Leak θ).rank = Fintype.card (ParamIdx n Leak)
def IsLeakInterlacing (n p : ℕ) (Leak : Finset (Fin n)) : Prop :=
  (Leak.filter (fun i : Fin n => i.val + 1 < p)).card ≤ 1 ∧ (Leak.filter (fun i : Fin n => p ≤ i.val + 1)).card ≤ 1 ∧ (p = n → Leak.card ≤ 1)
def Hyperplane (n : ℕ) (Leak : Finset (Fin n)) (a : Fin n) (l : {x : Fin n // x ∈ Leak}) : Set (Param n Leak) :=
  {θ | θ (Sum.inl l.1) + θ (Sum.inr l) = θ (Sum.inl a)}
noncomputable def minorPolyP {R : Type*} [CommRing R] (m : ℕ) (x : Fin m → R) (y : R) : R :=
  ∑ r ∈ Finset.range m, (-1 : R) ^ r * esymmOf Finset.univ x (m - 1 - r) * y ^ r

theorem theorem_1_1_a (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n) (a : Fin n) (ha : a.val + 1 < p) :
    let pFin : Fin n := ⟨p - 1, by omega⟩; let l := ⟨pFin, Finset.mem_singleton_self _⟩; let H := Hyperplane n {pFin} a l
    ¬ (H ⊆ SingularLocus n p {pFin}) ∧
    (∃ θZ : ParamIdx n {pFin} → ℤ, (∀ c, 0 < θZ c) ∧ (fun c => (θZ c : ℝ)) ∈ H \ SingularLocus n p {pFin}) ∧
    (∃ P : MvPolynomial (ParamIdx n {pFin}) ℝ, ({θ ∈ H | MvPolynomial.eval θ P ≠ 0}).Nonempty ∧
      {θ ∈ H | MvPolynomial.eval θ P ≠ 0} ⊆ H \ SingularLocus n p {pFin})
theorem theorem_1_1_b (n p : ℕ) (hn : 3 ≤ n) (_hp1 : 1 ≤ p) (_hpn : p ≤ n) (Leak : Finset (Fin n))
    (hUp : (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty)
    (a : Fin n) (ha : a.val + 1 < p) (ha_not : a ∉ Leak) (l : {x : Fin n // x ∈ Leak}) (hl : l.1.val + 1 ≤ p) :
    Hyperplane n Leak a l ⊆ SingularLocus n p Leak
theorem theorem_1_1_c (n p : ℕ) (hn : 3 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n) (Leak : Finset (Fin n))
    (hGLI : GenericallyLocallyIdentifiable n p Leak)
    (hNonempty : (∃ a : Fin n, a.val + 1 < p ∧ a ∉ Leak) ∧ (∃ l : Fin n, l ∈ Leak ∧ l.val + 1 ≤ p)) :
    (∀ (a : Fin n) (_ : a.val + 1 < p) (_ : a ∉ Leak) (l : {x : Fin n // x ∈ Leak}) (_ : l.1.val + 1 ≤ p),
       Hyperplane n Leak a l ⊆ SingularLocus n p Leak) ↔ (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty
theorem theorem_1_2_a (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    (minorSubmatrixPoly n p hp2 hpn).det = -(kappaPoly n p {pFin}) ^ (n - p + 1) * (∏ j, z j) *
      (∏ i, ∏ j ∈ Finset.Ioi i, (z i - z j)) * (∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)) * minorPolyP (p - 1) x y
theorem theorem_1_2_b (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n) (a : Fin (p - 1))
    (θ : Param n {pFin}) (hH : θ ∈ Hyperplane n {pFin} ⟨a.val, by omega⟩ ⟨pFin, Finset.mem_singleton_self _⟩) :
    ((minorSubmatrixPoly n p hp2 hpn).map (MvPolynomial.aeval θ)).det = -(κ ^ (n - p + 1) * ∏ i ∈ Finset.univ.erase a, x i) *
      (∏ j, z j) * (∏ i, ∏ j ∈ Finset.Ioi i, (z i - z j)) * (∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j))
theorem theorem_1_2_c_irreducible (m : ℕ) (hm : 2 ≤ m) :
    Irreducible (minorPolyP m (fun i : Fin m => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Unit) ℂ)) (MvPolynomial.X (Sum.inr ())))
theorem theorem_1_2_c_singularLocus_p_eq_n (n : ℕ) (hn : 3 ≤ n) (θ : Param n {nFin}) :
    θ ∈ SingularLocus n n {nFin} ↔ (∏ i, x i) * (∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)) * minorPolyP (n - 1) x y = 0
```

## Fidelity Map to Published Conjecture & Manuscript

- **Exact published objects & anti-loophole bridges (`SymmetricPoly.lean`, `Model.lean`):** Compartments `1..n` indexed by `Fin n` (`In = {0}`, `Out = {p - 1}`), explicit `n × n` compartmental matrix `A` bridged to `coeffPoly` (`charpoly_compartmentalMatrix_eq`), symbolic `jacobian` bridged to real analytic `deriv` (`jacobian_eq_partial_deriv`), `SingularLocus` bridged to nonzero nullvectors (`mem_singularLocus_iff_exists_nullvec`), and `GLI → IsLeakInterlacing` (`genericallyLocallyIdentifiable_imp_isLeakInterlacing`).
- **Disproof & exact global minor factorization (`MinorFactorization.lean`, `Dichotomy.lean`):** Division-free 4-step unimodular block reduction over `ℤ[θ]` proves Theorem 1.2(a) (`det M`, exact sign `-1`) and Theorem 1.2(b) (`H_{a,p}` specialization); elementary variable-peeling proves irreducibility of `P_m` over `ℂ` and full singular locus at `p = n` (Theorem 1.2(c)); explicit positive integer witness `posWitnessZ` certifies `¬ (H_{a,p} ⊆ S_M)` and principal Zariski-openness (Theorem 1.1(a)).
- **Positive resolution & sharp dichotomy (`Nullvectors.lean`, `Dichotomy.lean`):** Explicit 3-column (`l < p`), 4-column (`l = p`), and 2-column boundary (`k_{a+1,a} = 0`) nullvectors prove Theorem 1.1(b); combining with Theorem 1.1(a) and `GLI → IsLeakInterlacing` establishes the exact `Leak ∩ [p - 1] ≠ ∅` biconditional (Theorem 1.1(c)).
- **Non-vacuity controls (`NonVacuity.lean`):** Explicit `P_1, P_2, P_3` expansions, `(3, 2, {2})` witness `(2, 1, 1, 1)` (`det M = -4`), `(4, 3, {3})` disproofs, `(4, 4, {4})` positive distinct point `(1, 2, 6, 1, 3)` on `P_3 = 0`, Ahmed et al. Example 4.4 `(4, 3, {1, 3})` GLI + 3-col/4-col/boundary checks, joint satisfiability of `theorem_1_1_c` in both truth values, and `ahmed_shiu_conjecture_4_6_dichotomy`.
