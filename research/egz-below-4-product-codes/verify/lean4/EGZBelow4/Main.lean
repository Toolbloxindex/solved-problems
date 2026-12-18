module

public import EGZBelow4.Defs
public import EGZBelow4.GroupRing
public import EGZBelow4.Peeling
public import EGZBelow4.Submult
public import EGZBelow4.Asymptotics
public import EGZBelow4.Flexible
public import EGZBelow4.CodeKneser
public import EGZBelow4.Hollow
public import EGZBelow4.Lucas
public import EGZBelow4.Weighted

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Master Theorem Bundle (`egz_below_4_master`)

This file assembles the complete end-to-end formalization of
*Reduced-Nilpotency Group-Ring Bounds Below Base 4 for Erdos-Ginzburg-Ziv Constants,
Product-Code Hollow Bounds, and Weighted Zero-Sum Variants* (Zenodo concept DOI 10.5281/zenodo.25283553)
into a single master theorem `egz_below_4_master` covering:

- **Lemma 2.1 (`lem:ring`)**: Reduced group-ring structure, binomial expansion, `J^d` dimension,
  sharp nilpotency `J^S != 0`, `J^{S+1} = 0`, and minimal nilpotency threshold `(J^d)^L = 0`.
- **Lemma 2.2 (`lem:hz`)**: Han-Zhang elementary-symmetric cancellation identity and exact mod `p`
  evaluation at `L = Q = p^e`, `M = 2Q - 1`.
- **Theorem 1 (`thm:main`)**: Mixed `p`-group and prime-field EGZ / `g` / `w` bounds,
  composite submultiplicative bound, exact exponential base `Gamma_{p, p}` upper bound, limit,
  explicit bounds strictly below `4`, and Han-Zhang crossover.
- **Theorem 2 (`thm:flex`)**: Unequal error-space peeling, coordinate-capacity pruning,
  exact `s(F_2^n) = 2^n + 1`, globally optimal prime-layer chain bound, short zero-sum bound
  `eta(G) <= s(G) - exp(G) + 1`, and concrete witnesses `s(C_2 + C_6 + C_12) <= 45`,
  `s(C_2^8 + C_64) <= 205`.
- **Theorem 3 (`thm:hollow`)**: Self-contained Mirandola-Zemor code Kneser inequality,
  product-code hollow-set bound eq. (3.1), strict `|A| <= 2 b_p(n) - 1` for odd prime `p >= 3`
  and `n >= 2`, and concrete ternary cap-set improvements `w(F_3^4) <= 29`, `w(F_3^5) <= 70`,
  `w(F_3^6) <= 191`.
- **Theorem 4 (`thm:lucas`)**: Exact Lucas cancellation iff criterion, universal weighted
  squarefree sum obstruction, unconditional `s_L(G)` bound, exact small-capacity equality
  `s_L(G) = L + S`, and composite length allocations `s_{km}(G)`.
- **Theorem 5 (`thm:weighted`)**: Truncated-logarithm automorphism of `F_p[T]/(T^p)`,
  exact reduced moment rank `b_W(D; c)`, weighted EGZ bound `s_W(F_p^n) <= 1 + 2(p - 1) b_W(D_p; c)`,
  subgroup coset averaging, signed-weight bound, and concrete witnesses `s_{+-1}(F_3^2) <= 5`,
  `s_{+-1}(F_5^4) <= 89`, `s_{+-1}(F_7^4) <= 133`.
-/

@[expose] public section

namespace EGZBelow4

open Filter Topology

/-- **Master Theorem Bundle** uniting Lemmas 2.1-2.2, Theorems 1-5, and all concrete witnesses
of the paper *Reduced-Nilpotency Group-Ring Bounds Below Base 4 for Erdos-Ginzburg-Ziv Constants,
Product-Code Hollow Bounds, and Weighted Zero-Sum Variants*. -/
theorem egz_below_4_master :
    -- Lemma 2.1 (`lem:ring`): reduced group-ring basis, quotient dimension, and sharp nilpotency
    (∀ (p n : ℕ) [Fact p.Prime] (e : Fin n → ℕ),
      (∀ d : ℕ, 1 ≤ d →
        Module.finrank (ZMod p)
          (GroupRing p (PGroup p e) ⧸ (augIdeal p e ^ d).restrictScalars (ZMod p)) =
            boxCount (qOf p e) (d - 1)) ∧
      augIdeal p e ^ (olsonCap (qOf p e)) ≠ ⊥ ∧
      augIdeal p e ^ (olsonCap (qOf p e) + 1) = ⊥ ∧
      (∀ L d : ℕ, 1 ≤ L →
        ((augIdeal p e ^ d) ^ L = ⊥ ↔ olsonCap (qOf p e) / L + 1 ≤ d))) ∧
    -- Lemma 2.2 (`lem:hz`): Han-Zhang elementary-symmetric cancellation mod p
    (∀ (p e : ℕ) [Fact p.Prime] (j : ℕ), j ≤ p ^ e →
      (((2 * p ^ e - 1 - j).choose (p ^ e - j) : ℕ) : ZMod p) =
        if j = 0 ∨ j = p ^ e then 1 else 0) ∧
    -- Theorem 1 (`thm:main`): EGZ, g, w bounds, composite bound, Gamma asymptotics, crossover
    (∀ (p n : ℕ) [Fact p.Prime], 1 ≤ n →
      egzConst (Fin n → ZMod p) ≤ 1 + 2 * (p - 1) * bp p n ∧
      gConst (Fin n → ZMod p) - 1 ≤ 2 * (p - 1) * bp p n ∧
      wConst (Fin n → ZMod p) ≤ 2 * bp p n ∧
      (bp p n : ℝ) ≤ (Gamma p p) ^ n) ∧
    (∀ (m n : ℕ) (hm : 2 ≤ m), 1 ≤ n →
      have : NeZero m := ⟨by omega⟩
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
        (2 * n - 1).choose n < (2 * n).choose n)) ∧
    -- Theorem 2 (`thm:flex`): exact binary EGZ, optimal prime-layer chain, short zero-sums, witnesses
    (∀ n : ℕ, 1 ≤ n → egzConst (Fin n → ZMod 2) = 2 ^ n + 1) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ) (hm : ∀ i, 0 < m i), 2 ≤ Finset.univ.lcm m →
      have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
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
    ((have : ∀ i : Fin 3, NeZero (![2, 6, 12] i) := fun i => by fin_cases i <;> exact ⟨by decide⟩
      egzConst (∀ i : Fin 3, ZMod (![2, 6, 12] i)) ≤ 45) ∧
     (let e : Fin 9 → ℕ := fun i => if i.1 < 8 then 1 else 6
      egzConst (PGroup 2 e) ≤ 205)) ∧
    -- Theorem 3 (`thm:hollow`): Code Kneser, product-code hollow bound, strict < 2b, ternary witnesses
    (∀ (p n : ℕ) [Fact p.Prime], 1 ≤ n →
      wConst (Fin n → ZMod p) ≤
        bp p n + (MCount p n (hollowR0 p n) + (p - 2) * hollowH p n) / (p - 1) ∧
      (3 ≤ p → 2 ≤ n → wConst (Fin n → ZMod p) ≤ 2 * bp p n - 1)) ∧
    (wConst (Fin 4 → ZMod 3) ≤ 29 ∧
     wConst (Fin 5 → ZMod 3) ≤ 70 ∧
     wConst (Fin 6 → ZMod 3) ≤ 191) ∧
    -- Theorem 4 (`thm:lucas`): exact Lucas iff criterion, prescribed-length bound, composite allocations
    (∀ (p : ℕ) [Fact p.Prime] (L : ℕ), 1 ≤ L → ∀ g : ℕ,
      let M := L + g
      ((((M.choose L : ℕ) : ZMod p) ≠ 0) ∧
        ∀ j : ℕ, 1 ≤ j → j < L → (((M - j).choose (L - j) : ℕ) : ZMod p) = 0) ↔
      (L = pPart p L ∧ g % L = L - 1 ∧ (((g / L + 1 : ℕ) : ZMod p) ≠ 0))) ∧
    (∀ (p n k L : ℕ) [Fact p.Prime] (e : Fin n → ℕ),
      (∀ i, e i ≤ k) → 0 < L → p ^ k ∣ L →
      have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
      let Q₀ := pPart p L
      sLenConst (PGroup p e) L ≤ sLenConst (PGroup p e) Q₀ + L - Q₀ ∧
      sLenConst (PGroup p e) Q₀ + L - Q₀ ≤
        1 + L - Q₀ + 2 * (Q₀ - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / Q₀) ∧
      (olsonCap (qOf p e) < Q₀ → sLenConst (PGroup p e) L = L + olsonCap (qOf p e))) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (spec : List (ℕ × ℕ)),
      (∀ x ∈ spec, x.1.Prime) → (spec.map Prod.fst).prod = Finset.univ.lcm m →
      ∀ k' : ℕ, 1 ≤ k' →
      have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
      sLenConst (∀ i : Fin n, ZMod (m i)) (k' * compAllocLen spec) - 1 ≤
        compAllocCost m spec k') ∧
    -- Theorem 5 (`thm:weighted`): exact moment rank, weighted EGZ bound, signed witnesses
    (∀ (p n : ℕ) [Fact p.Prime] (W : Finset (ZMod p)) (c : ZMod p → ZMod p),
      ∑ w ∈ W, c w = 1 →
      (∀ D : ℕ,
        Module.finrank (ZMod p)
          (Submodule.span (ZMod p)
            (Set.range fun a : Fin n → ZMod p =>
              Submodule.Quotient.mk (p := (augIdealF p n ^ (D + 1)).restrictScalars (ZMod p))
                (weightedElem p n W c a))) = bW p n W c D) ∧
      sWeightedConst p n W ≤ 1 + 2 * (p - 1) * bW p n W c (Dp p n)) ∧
    (sWeightedConst 3 2 ({1, -1} : Finset (ZMod 3)) ≤ 5 ∧
     sWeightedConst 5 4 ({1, -1} : Finset (ZMod 5)) ≤ 89 ∧
     sWeightedConst 7 4 ({1, -1} : Finset (ZMod 7)) ≤ 133) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n _ e
    exact ⟨fun d hd => finrank_quot_augIdeal_pow e hd,
      augIdeal_pow_olsonCap_ne_bot e,
      augIdeal_pow_olsonCap_succ_eq_bot e,
      fun L d hL => augIdeal_pow_pow_eq_bot_iff e hL d⟩
  · intro p e _ j hj
    exact han_zhang_coeff_mod_p e j hj
  · intro p n _ hn
    have hp : p.Prime := Fact.out
    exact ⟨egzConst_fin_zmod_prime_le (by omega),
      gConst_fin_zmod_prime_le (by omega),
      wConst_fin_zmod_prime_le (by omega),
      bp_le_Gamma_pow hp.two_le hn⟩
  · intro m n hm hn
    exact ⟨egzConst_fin_zmod_composite_le hm (by omega),
      egzConst_fin_zmod_composite_le_Gamma hm hn⟩
  · intro p hp
    exact ⟨Gamma_explicit_bounds hp, tendsto_bp_rpow_inv hp⟩
  · intro P n hP hn
    exact ⟨fun hnP => two_mul_bp_eq_centralBinom hP hn hnP,
      fun hPn => two_mul_bp_lt_han_zhang hP hPn⟩
  · intro n hn
    exact egzConst_fin_zmod_two_eq hn
  · intro n m hm hM2
    exact egzConst_optimal_primeLayer_chain m hm hM2
  · exact ⟨witness_C2_C6_C12, witness_C2_8_C64⟩
  · intro p n _ hn
    exact ⟨wConst_fin_zmod_prime_le_product_code hn,
      fun hp3 hn2 => wConst_fin_zmod_odd_prime_le hp3 hn2⟩
  · exact ⟨witness_hollow_F3_4, witness_hollow_F3_5, witness_hollow_F3_6⟩
  · intro p _ L hL g
    exact lucas_cancellation_iff p hL g
  · intro p n k L _ e hek hL hQL
    have ⟨h1, h2⟩ := sLenConst_pgroup_prescribed_le e hek hL hQL
    exact ⟨h1, h2, fun hSlt => sLenConst_pgroup_eq_add_olsonCap e hek hL hQL hSlt⟩
  · intro n m hm spec hprimes hprod k' hk'
    exact sLenConst_compAlloc_le m hm spec hprimes hprod k' hk'
  · intro p n _ W c hc
    exact ⟨fun D => finrank_span_weightedElem_quot W c D, sWeightedConst_le_bW W c hc⟩
  · exact ⟨witness_signed_F3_2, witness_signed_F5_4, witness_signed_F7_4⟩

end EGZBelow4
