# Lean 4.33.1 Formalization Blueprint: D'Adderio-Riccardi-Siconolfi Section 11 Conjectures (11.4, 11.1, 11.3)

## Target Directory & Scope
- Manuscript: `paper.tex` (`paper.pdf`), resolving Conjectures 11.4, 11.1, and 11.3 of D'Adderio, Riccardi, and Siconolfi (*Combinatorial Theory* **5**(1), 2025; `arXiv:2311.09685v1`).
- Verification baseline: `verify/verify_dyck_inversion_symmetry.py` (`32,489/32,489` Dyck checks through `n = 7`, `0` failures).
- Note: Per instructions, `lake build` is NOT run here. This blueprint maps every theorem and lemma in `paper.tex` to concrete Lean 4.33.1 / Mathlib types, definitions, and proof obligations.

## Module Architecture (`DyckInversionSymmetry/`)

### 1. `DyckInversionSymmetry/Graphs.lean` (~180 LOC)
- Core types:
  - `LabelledGraph (n : ℕ) := SimpleGraph (Fin n)` (with `DecidableRel G.Adj`).
  - `IsCoComp (G : LabelledGraph n) : Prop := ∀ i j k : Fin n, i < j → j < k → ¬ G.Adj i j → ¬ G.Adj j k → ¬ G.Adj i k`.
  - `IsIntervalGraph (G : LabelledGraph n) : Prop := ∀ i k j : Fin n, i < k → k ≤ j → G.Adj i j → G.Adj i k`.
  - `graphFlip (G : LabelledGraph n) : LabelledGraph n` defined via `Fin.rev`.
  - `IsDyckGraph (G : LabelledGraph n) : Prop := IsIntervalGraph G ∧ IsIntervalGraph (graphFlip G)`.
  - `HessenbergFn (n : ℕ) := { h : Fin n → Fin n // Monotone h ∧ ∀ i, i ≤ h i }`, with equivalence `HessenbergFn n ≃ { G : LabelledGraph n // IsDyckGraph G }`.
  - `ltP (G : LabelledGraph n) (u v : Fin n) : Prop := u < v ∧ ¬ G.Adj u v`.
  - Lemma `ltP_trans`: `IsCoComp G → Transitive (ltP G)`.
  - Lemma `IsIntervalGraph.toCoComp`: `IsIntervalGraph G → IsCoComp G`.

### 2. `DyckInversionSymmetry/PermStats.lean` (~260 LOC)
- Permutations and compositions:
  - `Composition (n : ℕ)` represented via `Finset (Fin (n - 1))` (the cut set `cset α`) or positive `List ℕ` summing to `n`, with `lambdaOf : Composition n → List ℕ` (sorted descending) and `revComp : Composition n → Composition n`.
  - `invSetTilde (G : LabelledGraph n) (σ : Equiv.Perm (Fin n)) : Finset (Sym2 (Fin n))` and `invTilde (G : LabelledGraph n) (σ : Equiv.Perm (Fin n)) : ℕ`.
  - `coInvSet (G : LabelledGraph n) (π : Equiv.Perm (Fin n)) : Finset (Sym2 (Fin n))`.
  - Lemma `invSetTilde_eq_compl_coInvSet_symm`: proves equation `(2.1)` (`widetilde{Inv}_G(σ) = E \ CoInv_G(σ^{-1})`).
  - `desTilde (G : LabelledGraph n) (σ : Equiv.Perm (Fin n)) : Finset (Fin (n - 1))`.
  - `IsUnimodalSeg (G : LabelledGraph n) (w : List (Fin n)) : Prop` (the `G`-descent indices form a prefix `0, ..., k-1`).
  - `IsAdmissibleSeg (G : LabelledGraph n) (w : List (Fin n)) : Prop` (no `G`-descent and no nontrivial left-to-right `G`-maximum).
  - `NSet (G : LabelledGraph n) (α : Composition n) : Finset (Equiv.Perm (Fin n))`.
  - `NPoly (G : LabelledGraph n) (α : Composition n) : Polynomial ℤ := ∑ σ ∈ NSet G α, Polynomial.X ^ (invTilde G σ)`.

### 3. `DyckInversionSymmetry/Involution.lean` (~420 LOC, zero-sorry core of Theorem 1)
- Direct formalization of **Proposition 3.2** (single-block involution `phiSeg`):
  - Input: `G : LabelledGraph n`, `hG : IsCoComp G`, `w : List (Fin n)` with `w.Nodup` and `IsUnimodalSeg G w`.
  - Valley index `k := (desTildeSeg G w).length`.
  - Candidate index list `candL G w : List ℕ` (indices `r ∈ [k+1, m-1]` satisfying `∀ s ∈ [k, r-1], ltP G w[s] w[r]` and `(k = 0 ∨ ltP G w[r] w[k-1])`).
  - Three-branch definition `phiSeg G w`:
    1. `candL G w` nonempty: move `w[r]` (`r = min candL`) to index `k`.
    2. `candL G w = []` and `k ≥ 1`: move `w[k-1]` right past the maximal consecutive run of elements `<_P w[k-1]`.
    3. `candL G w = []` and `k = 0`: return `w`.
  - Lemmas (all purely finite list-indexing + `ltP_trans`):
    - `phiSeg_nodup`, `phiSeg_perm` (same underlying multiset).
    - `phiSeg_invSet_eq`: exact preservation of `invSetTildeSeg G w`.
    - `phiSeg_unimodal` and `phiSeg_des_card`: Case 1 increases descent count by 1, Case 2 decreases by 1.
    - `phiSeg_involutive`: `phiSeg G (phiSeg G w) = w`.
    - `phiSeg_fix_iff`: `phiSeg G w = w ↔ IsAdmissibleSeg G w`.
- Lifting to full permutations `PhiPerm G α` (acting on the first non-admissible segment of `σ`):
  - Theorem `sum_unimodal_sign_eq_card_N`:
    `∑ σ ∈ A_{G,S,α}, (-1 : ℤ) ^ (desTilde G σ \ cset α).card = (NSet G α ∩ {σ | coInvSet G σ⁻¹ = S}).card`.

### 4. `DyckInversionSymmetry/QSymExpansion.lean` (~350 LOC)
- Formalization of **Lemma 3.1**, **Theorem 1** (Conjecture 11.4), **Corollary 2** (Conjecture 11.1), and **Theorem 3** (Conjecture 11.3):
  - Finite-variable truncation `QSym_n(m)` as a subring of `MvPolynomial (Fin m) (Polynomial ℚ)` (with `m ≥ n` sufficient to distinguish all basis elements `M_β`, `L_{n,S}`, `Ψ_α`, `p_λ` of homogeneous degree `n`).
  - `omegaQSym` defined on `L_{n,S}` by `S ↦ n - ([n-1] \ S)` and extended linearly.
  - Formalization of `Psi_α` via `Psi_α = z_α * ∑_{β ≥ α} (1 / pi(α, β)) * M_β` and verification of `p_λ = ∑_{λ(α) = λ} Psi_α` and linear independence of `{Psi_α}` for `m ≥ n`.
  - Formalization of Theorem 2.1 (Alexandersson-Sulzgruber `L_{n,T} = ∑_{T ∈ U_α} (-1)^{|T \ cset α|} (1 / z_α) * Psi_α`) via Mobius inversion / hook-length forest argument (or imported as a verified finite-degree module theorem).
  - Theorem `conj_11_4_cocomp`, Corollary `conj_11_1_cocomp`, and Theorem `conj_11_3_symm` (3-line linear-independence deduction whenever `chi_G` is symmetric).

### 5. `DyckInversionSymmetry/ModularLaw.lean` (~450 LOC, standalone proof of Theorem 4)
- **Proposition 4.1 (`type1_modular_orbit`)**:
  - For any `G0 G1 G2 : LabelledGraph n` and `i < j < n - 1` satisfying conditions (i)-(iii) of Theorem 4(a), define the orbit pairing `σ ↦ Equiv.swap j (j+1) * σ`.
  - Prove `(1 + X) * P1(O) = X * P0(O) + P2(O)` in `Polynomial ℤ` by case split on the three orderings of `σ⁻¹ i` relative to `σ⁻¹ j < σ⁻¹ (j+1)` (Cases 1, 2a, 2b, 3), using `ring` on the polynomial identities.
  - Sum over `Finset.univ` (dividing by 2 or summing over `{σ | σ⁻¹ j < σ⁻¹ (j+1)}`) to obtain `type1_modular_law`.
- **Lemma 4.2 (`blockwise_decomp` and `flip_identity`)**:
  - Prove the ordered-partition decomposition `NPoly G α = ∑_{(S_1,...,S_k)} X^{cross} * ∏ NPoly (G|_{S_t}) (α_t)`.
  - Deduce `NPoly (graphFlip G) α = NPoly G (revComp α)` from single-block flip invariance `NPoly (graphFlip H) [m] = NPoly H [m]`, yielding `type2_modular_law`.
- **Proposition 4.3 (`clique_union_formula`)**:
  - Direct bijection with `f : Fin k → Fin r` and `∏ c, Equiv.Perm (I c)`, proving `NPoly (cliqueUnion m) α = (∏ c, qFactorial (m c)) * countAssignments m α`.
- **Theorem 4 (`conj_11_3_via_modular_law`)**:
  - Combine `type1_modular_law`, `type2_modular_law`, `clique_union_formula`, and the Abreu-Nigro modular-law reduction algorithm (`modular_law_uniqueness` on `HessenbergFn n` over `RatFunc ℚ`) to obtain `NPoly G α = NPoly G (lambdaOf α)`.

## Estimated Total Effort & Dependencies
- Total estimated Lean 4.33.1 footprint: ~1,660 LOC across 5 modules.
- Primary Mathlib imports: `Mathlib.Combinatorics.SimpleGraph.Basic`, `Mathlib.GroupTheory.Perm.Basic`, `Mathlib.Algebra.Polynomial.Basic`, `Mathlib.Algebra.MvPolynomial.Basic`, `Mathlib.Data.Finset.Basic`, `Mathlib.Data.List.Perm.Basic`.
- Zero real analysis or measure theory required; every step is finite combinatorics and exact polynomial/rational-function algebra.
