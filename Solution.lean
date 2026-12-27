module

public import EGZBelow4

/-!
# Reduced-Nilpotency Group-Ring Bounds Below Base 4 for EGZ Constants

Complete proofs of Theorems 1 through 5 from
[Reduced-Nilpotency Group-Ring Bounds Below Base 4 for Erdos-Ginzburg-Ziv Constants,
Product-Code Hollow Bounds, and Weighted Zero-Sum Variants](https://doi.org/10.5281/zenodo.25391999),
delegating to the `EGZBelow4` library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open EGZBelow4 Filter Topology

/-- Theorem 1 (`thm:main`): Sharp reduced-nilpotency EGZ, `g`, and `w` bounds below `4^n` for
prime fields `F_p^n` and composite moduli `C_m^n`, explicit two-sided bounds on `Gamma_{p, p} < 4`,
the exact asymptotic limit `b_p(n)^(1/n) -> Gamma_{p, p}`, and the Han-Zhang crossover at `n > P`. -/
theorem egz_below_4_main :
    (∀ (p n : ℕ) [Fact p.Prime], 1 ≤ n →
      egzConst (Fin n → ZMod p) ≤ 1 + 2 * (p - 1) * bp p n ∧
      gConst (Fin n → ZMod p) - 1 ≤ 2 * (p - 1) * bp p n ∧
      wConst (Fin n → ZMod p) ≤ 2 * bp p n ∧
      (bp p n : ℝ) ≤ (Gamma p p) ^ n) ∧
    (∀ (m n : ℕ) [NeZero m], 2 ≤ m → 1 ≤ n →
      egzConst (Fin n → ZMod m) ≤ 1 + 2 * (m - 1) * bp (largestPrimeFactor m) n ∧
      (egzConst (Fin n → ZMod m) : ℝ) ≤
        1 + 2 * ((m - 1 : ℕ) : ℝ) * (Gamma (largestPrimeFactor m) (largestPrimeFactor m)) ^ n) ∧
    (∀ p : ℕ, 2 ≤ p →
      (4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) ≤ Gamma p p ∧
       Gamma p p ≤ 4 * (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (2 : ℝ) ^ (-(p : ℝ))) ∧
       4 * (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (2 : ℝ) ^ (-(p : ℝ))) < 4) ∧
      Tendsto (fun n : ℕ => (bp p n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (nhds (Gamma p p))) ∧
    (∀ P n : ℕ, 2 ≤ P → 1 ≤ n →
      (n ≤ P → 2 * bp P n = (2 * n).choose n) ∧
      (P < n →
        2 * bp P n ≤ 2 * (2 * n - 2).choose n ∧
        2 * (2 * n - 2).choose n < (2 * n - 1).choose n ∧
        (2 * n - 1).choose n < (2 * n).choose n)) := by
  have hm := egz_below_4_master
  refine ⟨hm.2.2.1, ?_, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩
  intro m n _ hm2 hn
  convert hm.2.2.2.1 m n hm2 hn

/-- Theorem 2 (`thm:flex`): Exact binary EGZ `s(F_2^n) = 2^n + 1`, globally optimal nonincreasing
prime-layer chain bounds for arbitrary finite abelian groups with strict improvement whenever
some invariant factor is smaller than the exponent, and the mixed-group witnesses
`s(C_2 + C_6 + C_12) <= 45` and `s(C_2^8 + C_64) <= 205`. -/
theorem egz_flexible_prime_layer_bounds :
    (∀ n : ℕ, 1 ≤ n → egzConst (Fin n → ZMod 2) = 2 ^ n + 1) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ) [∀ i, NeZero (m i)], (∀ i, 0 < m i) → 2 ≤ Finset.univ.lcm m →
      let M := Finset.univ.lcm m
      ∃ qs_opt : List ℕ,
        (∀ q ∈ qs_opt, q.Prime) ∧
        qs_opt.prod = M ∧
        (primeLayerCosts m qs_opt).Pairwise (fun x y => y.2 ≤ x.2) ∧
        egzConst (∀ i : Fin n, ZMod (m i)) ≤ chainCost (primeLayerCosts m qs_opt) ∧
        (∀ qs : List ℕ, (∀ q ∈ qs, q.Prime) → qs.prod = M →
          chainCost (primeLayerCosts m qs_opt) ≤ chainCost (primeLayerCosts m qs)) ∧
        chainCost (primeLayerCosts m qs_opt) ≤ 1 + 2 * (M - 1) * bp (largestPrimeFactor M) n ∧
        ((∃ i₀ : Fin n, m i₀ < M) →
          chainCost (primeLayerCosts m qs_opt) < 1 + 2 * (M - 1) * bp (largestPrimeFactor M) n)) ∧
    (egzConst (ZMod 2 × ZMod 6 × ZMod 12) ≤ 45 ∧
     (let e : Fin 9 → ℕ := fun i => if i.1 < 8 then 1 else 6
      egzConst (PGroup 2 e) ≤ 205)) := by
  refine ⟨fun _ hn => egzConst_fin_zmod_two_eq hn, ?_, ⟨?_, witness_C2_8_C64⟩⟩
  · intro n m _ hm hM
    convert egzConst_optimal_primeLayer_chain m hm hM
  · have : ∀ i : Fin 3, NeZero (![2, 6, 12] i) := fun i => by fin_cases i <;> exact ⟨by decide⟩
    let iso : (ZMod 2 × ZMod 6 × ZMod 12) ≃+ (∀ i : Fin 3, ZMod (![2, 6, 12] i)) :=
      { toFun := fun x i =>
          match i with
          | ⟨0, _⟩ => x.1
          | ⟨1, _⟩ => x.2.1
          | ⟨2, _⟩ => x.2.2
        invFun := fun f => (f 0, f 1, f 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun f => by funext i; fin_cases i <;> rfl
        map_add' := fun _ _ => by funext i; fin_cases i <;> rfl }
    rw [egzConst_eq_of_addEquiv iso]
    exact witness_C2_C6_C12

/-- Theorem 3 (`thm:hollow`): Product-code bound for `p`-hollow sets in `F_p^n` via
Mirandola-Zemor's code Kneser inequality, strict bound `w(F_p^n) <= 2 b_p(n) - 1` for odd primes
`p >= 3` and `n >= 2`, and strict ternary cap-set improvements beating Petrov at `n = 4, 5, 6`. -/
theorem egz_product_code_hollow_bound :
    (∀ (p n : ℕ) [Fact p.Prime], 1 ≤ n →
      wConst (Fin n → ZMod p) ≤
        bp p n + (MCount p n (hollowR0 p n) + (p - 2) * hollowH p n) / (p - 1) ∧
      (3 ≤ p → 2 ≤ n → wConst (Fin n → ZMod p) ≤ 2 * bp p n - 1)) ∧
    (wConst (Fin 4 → ZMod 3) ≤ 29 ∧
     wConst (Fin 5 → ZMod 3) ≤ 70 ∧
     wConst (Fin 6 → ZMod 3) ≤ 191) := by
  refine ⟨fun p n _ hn => ⟨wConst_fin_zmod_prime_le_product_code hn,
      fun hp3 hn2 => wConst_fin_zmod_odd_prime_le hp3 hn2⟩,
    ⟨witness_hollow_F3_4, witness_hollow_F3_5, witness_hollow_F3_6⟩⟩

/-- Theorem 4 (`thm:lucas`): Exact Lucas cancellation iff criterion, unconditional prescribed-length
`s_L(G)` upper bound and small-capacity exact equality for abelian `p`-groups, and composite
length-allocation bounds `s_{k' * prod L_t}(G)`. -/
theorem egz_lucas_prescribed_lengths :
    (∀ (p : ℕ) [Fact p.Prime] (L : ℕ), 1 ≤ L → ∀ g : ℕ,
      let M := L + g
      ((((M.choose L : ℕ) : ZMod p) ≠ 0) ∧
        ∀ j : ℕ, 1 ≤ j → j < L → (((M - j).choose (L - j) : ℕ) : ZMod p) = 0) ↔
      (L = pPart p L ∧ g % L = L - 1 ∧ (((g / L + 1 : ℕ) : ZMod p) ≠ 0))) ∧
    (∀ (p n k L : ℕ) [Fact p.Prime] (e : Fin n → ℕ) [∀ i, NeZero (p ^ e i)],
      (∀ i, e i ≤ k) → 0 < L → p ^ k ∣ L →
      let Q₀ := pPart p L
      sLenConst (PGroup p e) L ≤ sLenConst (PGroup p e) Q₀ + L - Q₀ ∧
      sLenConst (PGroup p e) Q₀ + L - Q₀ ≤
        1 + L - Q₀ + 2 * (Q₀ - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / Q₀) ∧
      (olsonCap (qOf p e) < Q₀ → sLenConst (PGroup p e) L = L + olsonCap (qOf p e))) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ) [∀ i, NeZero (m i)], (∀ i, 0 < m i) →
      ∀ (spec : List (ℕ × ℕ)),
      (∀ x ∈ spec, x.1.Prime) → (spec.map Prod.fst).prod = Finset.univ.lcm m →
      ∀ k' : ℕ, 1 ≤ k' →
      sLenConst (∀ i : Fin n, ZMod (m i)) (k' * (spec.map (fun x => x.1 ^ (1 + x.2))).prod) - 1 ≤
        compAllocCost m spec k') := by
  have hlen : ∀ spec : List (ℕ × ℕ),
      (spec.map (fun x => x.1 ^ (1 + x.2))).prod = compAllocLen spec := by
    intro spec
    induction spec with
    | nil => rfl
    | cons x rest ih =>
      rcases x with ⟨q, a⟩
      simp [compAllocLen, ih]
  refine ⟨fun p _ L hL g => lucas_cancellation_iff p hL g, ?_, ?_⟩
  · intro p n k L _ e _ hek hL hQL
    have ⟨h1, h2⟩ := sLenConst_pgroup_prescribed_le e hek hL hQL
    have h3 := fun hSlt => sLenConst_pgroup_eq_add_olsonCap e hek hL hQL hSlt
    convert And.intro h1 (And.intro h2 h3)
  · intro n m _ hm spec hprimes hprod k' hk'
    rw [hlen spec]
    convert sLenConst_compAlloc_le m hm spec hprimes hprod k' hk'

/-- Theorem 5 (`thm:weighted`): Truncated-logarithm weighted zero-sum upper bound
`s_W(F_p^n) <= 1 + 2(p - 1) b_W(D_p; c)` for any weight set `W ⊆ F_p` and unit-sum coefficients `c`,
together with the signed-weight witnesses `s_{+-1}(F_3^2) <= 5`, `s_{+-1}(F_5^4) <= 89`, and
`s_{+-1}(F_7^4) <= 133`. -/
theorem egz_weighted_truncated_log_bound :
    (∀ (p n : ℕ) [Fact p.Prime] (W : Finset (ZMod p)) (c : ZMod p → ZMod p),
      ∑ w ∈ W, c w = 1 →
      sWeightedConst p n W ≤ 1 + 2 * (p - 1) * bW p n W c (Dp p n)) ∧
    (sWeightedConst 3 2 ({1, -1} : Finset (ZMod 3)) ≤ 5 ∧
     sWeightedConst 5 4 ({1, -1} : Finset (ZMod 5)) ≤ 89 ∧
     sWeightedConst 7 4 ({1, -1} : Finset (ZMod 7)) ≤ 133) := by
  exact ⟨fun p n _ W c hc => sWeightedConst_le_bW W c hc,
    ⟨witness_signed_F3_2, witness_signed_F5_4, witness_signed_F7_4⟩⟩

#print axioms egz_below_4_main
#print axioms egz_flexible_prime_layer_bounds
#print axioms egz_product_code_hollow_bound
#print axioms egz_lucas_prescribed_lengths
#print axioms egz_weighted_truncated_log_bound
