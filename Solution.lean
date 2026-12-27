module

public import MatsuiMultistateASEP

/-!
# Exact Braid-Fusion Positivity Cone and TASEP Limit for the Multi-State ASEP

Proofs of the five main statements exported by `Challenge.lean`, backed by the
complete `MatsuiMultistateASEP` library.
-/

@[expose] public section

open MatsuiMultistateASEP Asymptotics Filter Topology

/-- Theorem 1(b): Disproof of Matsui Conjecture 1 (Eqs. (34)-(35)) for every `l ≥ 2`,
every `0 < q < 1`, and every `γ ∈ (q^l, 1)` via the geometric family `c_r = γ^{r - 1}`. -/
theorem matsui_theorem1_disproof_conj1 (l : ℕ) (hl : 2 ≤ l) (q γ : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hγ0 : q ^ l < γ) (hγ1 : γ < 1) :
    let c : Fin l → ℝ := fun r => γ ^ r.val
    matsuiConj1Ineqs l q c ∧
    combM l q c (⟨0, Nat.zero_lt_succ l⟩, ⟨2, Nat.lt_succ_of_le hl⟩)
      (⟨1, Nat.lt_succ_of_le (Nat.le_of_succ_le hl)⟩,
       ⟨1, Nat.lt_succ_of_le (Nat.le_of_succ_le hl)⟩) < 0 ∧
    ¬ IsMarkovGen (combM l q c) :=
  theorem1b_disproof_conj1 l hl q γ hq0 hq1 hγ0 hγ1

/-- Theorem 2: Exact Braid-Fusion Identity expressing the fused `m^2`-crossing rectangular
Hecke braid operator `B̂_m` as an alternating `q`-binomial sum of fused Temperley-Lieb
generators `e_i^{(l; k)}` uniformly for all `l ≥ 1`, `1 ≤ m ≤ l`, and `q > 0`. -/
theorem matsui_theorem2_braid_fusion_identity (l m : ℕ) (hl : 1 ≤ l) (hm1 : 1 ≤ m) (hml : m ≤ l)
    (q : ℝ) (hq : 0 < q) :
    fusedBraid l m q =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * q ^ (-((m * (m - k) : ℕ) : ℤ)) * qBinom q m k) • fusedE l k q :=
  theorem2_braid_fusion_identity l m hl hm1 hml q hq

/-- Theorem 3: Exact simplicial positivity cone characterization for every `l ≥ 1` and `q > 0`,
with `l` top-row facets `L_top` and fused-braid extreme rays `extremeRay`. -/
theorem matsui_theorem3_simplicial_positivity_cone (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q)
    (c : Fin l → ℝ) :
    let qt := min q q⁻¹
    (IsMarkovGen (combM l q c) ↔ ∀ i : Fin l, 0 ≤ L_top l i c qt) ∧
    (IsStrictlyPosGen (combM l q c) ↔ ∀ i : Fin l, 0 < L_top l i c qt) ∧
    (c = ∑ m : Fin l, L_top l m c qt • extremeRay l qt m) :=
  theorem3_simplicial_positivity_cone l hl q hq c

/-- Theorem 4(a)-(b): Exact `O(q²)` convergence as `q → 0⁺` to the capacity-truncated
multi-state TASEP limit, sharp monotone positivity simplex `a₁ ≥ ... ≥ a_l ≥ 0`, and
disproof of Conjecture 2 independent controllability for every `l ≥ 3`. -/
theorem matsui_theorem4_tasep_limit_and_simplex :
    (∀ (l : ℕ), 1 ≤ l → ∀ (a : Fin l → ℝ) (row col : TwoSite l),
      (fun q : ℝ => combM l q (fun r => q ^ ((r.val + 1) * l) * a r) row col -
        tasepLimitM l a row col) =O[nhdsWithin 0 (Set.Ioi 0)] (fun q : ℝ => q ^ 2)) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (a : Fin l → ℝ),
      (IsMarkovGen (tasepLimitM l a) ↔
        (∀ i : Fin l, 0 ≤ a i) ∧ ∀ i j : Fin l, i ≤ j → a j ≤ a i) ∧
      (IsStrictLeftTASEP (tasepLimitM l a) ↔
        (∀ i : Fin l, 0 < a i) ∧ ∀ i j : Fin l, i < j → a j < a i)) ∧
    (∀ (l : ℕ) (hl : 3 ≤ l),
      ∃ a : Fin l → ℝ, a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hl⟩ = 1 ∧
        (∀ i : Fin l, 0 < i.val → 0 < a i ∧ a i < 1) ∧
        ¬ IsMarkovGen (tasepLimitM l a)) :=
  ⟨fun l hl a row col => theorem4a_tasep_convergence l hl a row col,
   fun l hl a => theorem4b_tasep_monotone_simplex l hl a,
   fun l hl => theorem4b_disproof_conj2_controllability l hl⟩

/-- Corollary 6.2: Mirror `q → +∞` rightward-hopping multi-state TASEP limit. -/
theorem matsui_cor6_2_mirror_tasep (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) (row col : TwoSite l) :
    Filter.Tendsto
      (fun q : ℝ => combM l q (fun r => q ^ (-(((r.val + 1) * l : ℕ) : ℤ)) * a r) row col)
      Filter.atTop (nhds (tasepLimitM l a (row.2, row.1) (col.2, col.1))) :=
  cor6_2_mirror_tasep l hl a row col

#print axioms matsui_theorem1_disproof_conj1
#print axioms matsui_theorem2_braid_fusion_identity
#print axioms matsui_theorem3_simplicial_positivity_cone
#print axioms matsui_theorem4_tasep_limit_and_simplex
#print axioms matsui_cor6_2_mirror_tasep
