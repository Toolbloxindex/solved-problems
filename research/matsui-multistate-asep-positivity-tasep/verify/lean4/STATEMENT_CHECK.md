# Statement Check: Resolution of Matsui (J. Stat. Phys. 158(1), 2015) Conjectures 1 and 2

Target: Conjectures 1 and 2 of Chihiro Matsui (*Multi-state asymmetric simple exclusion processes*, *J. Stat. Phys.* 158(1), 158-191, 2015; `doi:10.1007/s10955-014-1121-9`, `arXiv:1311.7473v3`): positivity conditions for fused spin-`l/2` Temperley-Lieb Markov generators `M^{(l)}(c; q)` (Conjecture 1) and the `q -> 0+` multi-state TASEP limit and independent parameter controllability (Conjecture 2).

## Verbatim Lean 4 Declarations (`MatsuiMultistateASEP`, standard axioms only)

```lean
noncomputable def qBinom (q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then qFact q n / (qFact q k * qFact q (n - k)) else 0
noncomputable def L_top (l : ℕ) (i : Fin l) (c : Fin l → ℝ) (u : ℝ) : ℝ :=
  L_si l (l - 1 - i.val) i.val c u
noncomputable def combM (l : ℕ) (q : ℝ) (c : Fin l → ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  ∑ r : Fin l, (qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val * c r) • fusedM l (r.val + 1) q
def IsMarkovGen {l : ℕ} (M : Matrix (TwoSite l) (TwoSite l) ℝ) : Prop :=
  (∀ col, ∑ row : TwoSite l, M row col = 0) ∧ (∀ row col, row ≠ col → 0 ≤ M row col) ∧ (∀ col, M col col ≤ 0)
def IsStrictlyPosGen {l : ℕ} (M : Matrix (TwoSite l) (TwoSite l) ℝ) : Prop :=
  IsMarkovGen M ∧ (∀ row col, IsParticleConservingOffDiag row col → 0 < M row col) ∧
  (∀ col : TwoSite l, (col.1.val, col.2.val) ≠ (0, 0) → (col.1.val, col.2.val) ≠ (l, l) → M col col < 0)
def matsuiConj1Ineqs (l : ℕ) (q : ℝ) (c : Fin l → ℝ) : Prop :=
  (∀ r : Fin l, 0 < (-1 : ℝ) ^ r.val * bTilde c r) ∧
  (∀ (s : ℕ), 1 ≤ s → s < l → ∀ (i : Fin l), i.val + 1 + s ≤ l →
    0 < ∑ k ∈ Finset.range (s + 1),
      q ^ ((s - 1) * k) * qBinom q s k * (if h : i.val + k < l then bTilde c ⟨i.val + k, h⟩ else 0) * (-1 : ℝ) ^ i.val)

theorem theorem1b_disproof_conj1 (l : ℕ) (hl : 2 ≤ l) (q γ : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hγ0 : q ^ l < γ) (hγ1 : γ < 1) :
    let c : Fin l → ℝ := fun r => γ ^ r.val
    matsuiConj1Ineqs l q c ∧
    combM l q c (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) < 0 ∧ ¬ IsMarkovGen (combM l q c)
theorem theorem2_braid_fusion_identity (l m : ℕ) (hl : 1 ≤ l) (hm1 : 1 ≤ m) (hml : m ≤ l) (q : ℝ) (hq : 0 < q) :
    fusedBraid l m q = ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k * q ^ (-((m * (m - k) : ℕ) : ℤ)) * qBinom q m k) • fusedE l k q
theorem theorem3_simplicial_positivity_cone (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q) (c : Fin l → ℝ) :
    let qt := min q q⁻¹
    (IsMarkovGen (combM l q c) ↔ ∀ i : Fin l, 0 ≤ L_top l i c qt) ∧
    (IsStrictlyPosGen (combM l q c) ↔ ∀ i : Fin l, 0 < L_top l i c qt) ∧
    (c = ∑ m : Fin l, L_top l m c qt • extremeRay l qt m)
theorem theorem4a_tasep_convergence (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) (row col : TwoSite l) :
    (fun q : ℝ => combM l q (fun r => q ^ ((r.val + 1) * l) * a r) row col - tasepLimitM l a row col) =O[nhdsWithin 0 (Set.Ioi 0)] (fun q : ℝ => q ^ 2)
theorem theorem4b_tasep_monotone_simplex (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) :
    (IsMarkovGen (tasepLimitM l a) ↔ (∀ i : Fin l, 0 ≤ a i) ∧ ∀ i j : Fin l, i ≤ j → a j ≤ a i) ∧
    (IsStrictLeftTASEP (tasepLimitM l a) ↔ (∀ i : Fin l, 0 < a i) ∧ ∀ i j : Fin l, i < j → a j < a i)
theorem theorem4b_disproof_conj2_controllability (l : ℕ) (hl : 3 ≤ l) :
    ∃ a : Fin l → ℝ, a ⟨0, by omega⟩ = 1 ∧ (∀ i : Fin l, 0 < i.val → 0 < a i ∧ a i < 1) ∧ ¬ IsMarkovGen (tasepLimitM l a)
theorem cor6_2_mirror_tasep (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) (row col : TwoSite l) :
    Filter.Tendsto (fun q : ℝ => combM l q (fun r => q ^ (-(((r.val + 1) * l : ℕ) : ℤ)) * a r) row col)
      Filter.atTop (nhds (tasepLimitM l a (row.2, row.1) (col.2, col.1)))
```

## Fidelity Map to Published Conjectures & Paper

- **Fused TL Generators & Exact Matrix Elements (`QBinom.lean`, `FusedTL.lean`):** Singularity-free `qInt`, `qFact`, `qBinom` (Lemmas 2.1 & 5.1); exact spin-`l/2` diamond operators `D_r` (`prop2_2_diamond_nested`), closed single-sum matrix elements (`prop2_3_closed_form`), zero column sums (`prop2_3_zero_col_sum`), and `q <-> q⁻¹` site-swap symmetry (`cor2_4_q_inv_swap`).
- **Disproof of Conjecture 1 (`Conj1Disproof.lean`):** `theorem1a_exact_boundary` proves exact boundary rates; `theorem1b_disproof_conj1` disproves Matsui Eqs. (34)-(35) (`matsuiConj1Ineqs`) for every `l >= 2` and `0 < q < 1` via `c_r = γ^{r-1}`, `γ ∈ (q^l, 1)`.
- **Exact Braid-Fusion Identity & Simplicial Cone (`BraidFusion.lean`, `PositivityCone.lean`):** Uniform all-`q > 0` (including `q = 1`) proof of `lemma4_1_end_uq_finrank`, `lemma4_2_fusedE_column_0l`, `lemma4_3_single_path_braid`, and `theorem2_braid_fusion_identity`; exact simplicial positivity cone (`theorem3_simplicial_positivity_cone`), top-row facet irredundancy (`theorem3_irredundancy`), lower-facet redundancy (`theorem3_lower_facets_redundant`), and isotropic `q = 1` hypergeometric kernel (`cor5_2_q1_hypergeom_kernel`).
- **TASEP Limit, Resolution of Conjecture 2 & Controls (`TASEPLimit.lean`, `NonVacuity.lean`):** Exact `q -> 0+` valuation (`lemma6_1_valuation`), `O(q^2)` TASEP limit (`theorem4a_tasep_convergence`), sharp monotone simplex & Conjecture 2 refutation (`theorem4b_tasep_monotone_simplex`, `theorem4b_disproof_conj2_controllability`, `theorem4b_disproof_conj2_unnormalized`), facet/batch-ray convergence (`theorem4c_facet_convergence`, `theorem4c_batch_rays_and_decomp`), mirror `q -> +infty` limit (`cor6_2_mirror_tasep`), and verified controls (`control_l2_matsui_prop2`, `control_ce_l2_half`, `control_ce_l3_half`, `control_l3_simplicial_cone`, `control_tasep_witnesses`, `matsui_conjectures_1_and_2_resolution`).
