# Statement Check: Disproof of `PPT^3` & Unbounded Entanglement-Breaking Indices (`k+1`)

Target: Christandl's `PPT^2` / `PPT^k` conjectures, Chiribella-Davidson-Paulsen-Rahaman `IPT^k`, and Tomás Correia (2026), *"Disproof of the PPT^3 Conjecture and Unbounded Entanglement-Breaking Indices for Finite-Dimensional IPT Quantum Channels"* (`doi:10.5281/zenodo.25118710`, concept `10.5281/zenodo.25118709`). Unconditionally disproves complex and real `PPT^3` / `IPT^3` and proves that for every `k >= 3` there exists a single purely rational unital trace-preserving IPT (hence PPT) channel with strictly positive definite Choi matrix and exact entanglement-breaking index `k + 1` over both `ℝ` and `ℂ`.

## Verbatim Lean 4 Declarations (`PPTkUnbounded`, 32 files, 3,290 LOC, 14 audited decls)

```lean
-- PPTkUnbounded/Main.lean
theorem ppt3_disproved_real :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ, Certified P 3 ∧
      ¬ Sep (powerChoi P 3) ∧ ¬ BreaksEntanglement (P ^ 3) ∧
      Sep (powerChoi P 4) ∧ IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} 4

theorem ppt3_disproved_complex :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℂ, Certified P 3 ∧
      ¬ Sep (powerChoi P 3) ∧ ¬ BreaksEntanglement (P ^ 3) ∧
      Sep (powerChoi P 4) ∧ IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} 4

theorem pptk_unbounded_index_complex (k : ℕ) (hk : 3 ≤ k) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℂ, Certified P k ∧
      (∃ R : Channel d ℝ, Certified R k ∧ P = complexify R) ∧
      ¬ Sep (powerChoi P k) ∧ Sep (powerChoi P (k+1)) ∧
      IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} (k+1)

theorem unital_posdef_unbounded_index (k : ℕ) (_hk : 3 ≤ k) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ,
      Certified P k ∧ Certified (complexify P) k ∧
      P 1 = 1 ∧ complexify P 1 = 1 ∧
      (choi P).PosDef ∧ (choi (complexify P)).PosDef

theorem no_uniform_eb_bound (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ,
      Certified P N ∧ Certified (complexify P) N ∧
      ¬ BreaksEntanglement (P ^ N) ∧ ¬ BreaksEntanglement (complexify P ^ N) ∧
      ¬ Sep (powerChoi P N) ∧ ¬ Sep (powerChoi (complexify P) N)
```

## Fidelity Map to Published Conjecture & Manuscript

- **Channel, Choi & certificate structure (`Basic.lean`, `Certificate.lean`, `Operational.lean`):** `Channel d K` is `Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K`; `choi` is input-first (`choi_act`, `act_choi`), `power_entry` identifies `powerChoi P m` with composition power `P^[m]`, `sep_iff_finite` identifies `Sep` with finite nonnegative rank-one product sums, and `eb_iff_breaks` equates Choi separability to operational entanglement breaking across all finite reference dimensions.
- **What `Certified P k` guarantees (`Certificate.lean`, `Complex.lean`):** Entrywise rationality over `ℚ` (zero imaginary part over `ℂ`), complete positivity + trace preservation (`cptp`), unitality (`P 1 = 1`), strict Choi positivity (`Matrix.PosDef`), both partial-transpose equalities (`ipt`) and PSDs (`ppt`), an explicit rational complex-block-positive Hermitian witness pairing to `-1` at power `k` (lifted via transpose averaging in `Complex.lean`), separability at `k + 1`, and `IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} (k + 1)`.
- **Symbolic qubit-initialized induction (`Seed.lean` .. `Core` / `Main.lean`):** Fully symbolic finite-set and matrix proof with zero generated tables or external solver outputs, matching Theorems 1, 2, and 3 simultaneously over both `ℝ` and `ℂ` (`simultaneous_index`, `pptk_unbounded_index_real/complex`, `no_uniform_eb_bound`).
- **Axiom & build audit (`PPTkUnbounded/AxiomsCheck.lean`):** Zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`; `14/14` audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
