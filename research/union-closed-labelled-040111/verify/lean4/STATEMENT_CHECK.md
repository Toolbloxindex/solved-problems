# Statement Check: Breaking 2/5 for Frankl's Union-Closed Sets Conjecture (`0.40111`)

Target: Frankl's Union-Closed Sets Conjecture (1979) and Tomás Correia (2026), *"Breaking the Two-Fifths Barrier for Frankl's Union-Closed Sets Conjecture via Resampled Labelled Unions and Four-Indicator Divergence Certificates"* (`doi:10.5281/zenodo.25113498`, concept `10.5281/zenodo.25113497`). Proves the first rigorous universal lower bound strictly exceeding `2/5 = 0.40`: every finite union-closed family of distinct finite sets with nonempty union has an element belonging to strictly more than `40111/100000 = 0.40111` of its members.

## Verbatim Lean 4 Declarations (`UnionClosed040111`, 86 files, 12,277 LOC, 134 audited decls)

```lean
-- UnionClosed040111/Main.lean
theorem union_closed_frequency {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, 100000 * (F.filter (fun A => x ∈ A)).card > 40111 * F.card

-- UnionClosed040111/Labelled.lean & Assembly.lean
-- Inside labelledGain:
--   (1 + 1 / 10000000) * H X ≤
--     3 / 7 * H ((X.prod X).map join) +
--     4 / 7 * ((∑ j : Bool, ∑ k : Bool, H (returned μ j k)) / 4)
theorem labelled_inequality {ι : Type*} [Fintype ι] [DecidableEq ι] :
    LabelledInequality ι
```

## Fidelity Map to Published Conjecture & Manuscript

- **Exact conjecture statement (`Main.lean`, `Family.lean`):** `union_closed_frequency` quantifies over an arbitrary type `α` with decidable equality (no finiteness assumption on `α`) and any finite union-closed family `F : Finset (Finset α)` with at least one nonempty member `A ∈ F`. The conclusion `100000 * (F.filter (fun A => x ∈ A)).card > 40111 * F.card` is exact integer arithmetic equivalent to `|{A ∈ F : x ∈ A}| / |F| > 40111/100000 = 0.40111`, with zero numerical, probabilistic, or certificate hypotheses.
- **Word encoding & contradiction (`Family.lean`):** `frequency_of_labelled` handles singleton families directly and encodes larger families injectively on coordinates in `F.biUnion id`, sending set union to coordinatewise Boolean disjunction. Union closure keeps `Z = X ∨ Y` and all four resampled unions `U_{jk}` inside `F`, bounding every output entropy by `log |F| = H(X)` and yielding a contradiction if every element frequency is `<= 40111/100000`.
- **Labelled-union entropy inequality & four-indicator Shearer theorem (`Shearer.lean`, `Decoupling.lean`, `Posterior.lean`, `Assembly.lean`):** `labelled_inequality` proves the shared-label resampling gain `(3/7) H(Z) + (4/7) bar{H}(U) >= (1 + 10^{-7}) H(X)` for arbitrary finite coordinate types by transporting `labelled_fin` via `reindex_labelled`, discharging the posterior continuum without any posterior mesh via `shearer_four` (`gamma = 3/4`) and square decoupling.
- **Pure-kernel band & low-entropy certificates (`Cert/Band0..22.lean`, `Low.lean`, `LowStrategy.lean`):** All `23` entropy bands (`114,448` unordered grid rows and `96,596` dual reference-pair obligations) plus `180` analytic low-entropy subintervals below `3/10000` are checked in the Lean kernel using `decide +kernel` (zero `native_decide`).
- **Axiom & build audit (`UnionClosed040111/AxiomsCheck.lean`):** Zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`; `134/134` audited declarations depend strictly on standard axioms (`108` on `[propext, Classical.choice, Quot.sound]`, `25` on `[propext, Quot.sound]`, `1` on `[propext]`).
