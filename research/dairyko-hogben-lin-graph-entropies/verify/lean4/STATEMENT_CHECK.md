# Statement Check: Dairyko et al. (2017) Conjectures 1.2, 1.3, and 3.3

Target: Conjectures 1.2, 1.3, and 3.3 of M. Dairyko, L. Hogben, J. C.-H. Lin, J. Lockhart, D. Roberson, S. Severini, and M. Young, *"Note on von Neumann and Renyi entropies of a graph"*, *Linear Algebra Appl.* **521** (2017), 240-253 (`doi:10.1016/j.laa.2017.01.037`, `arXiv:1609.00420`; note `arXiv:1610.09334` is an unrelated CV paper by Baek et al.). Density matrix `rho(G) = L(G) / (2m)` with sorted Laplacian eigenvalues `mu_0 >= ... >= mu_{n-1} = 0`, von Neumann entropy `S(G) = -sum rho_i log_2 rho_i`, Renyi entropy `H_alpha(G) = (1/(1 - alpha)) log_2 (sum rho_i^alpha)`, and min-entropy `H_inf(G) = -log_2(mu_0 / (2m))`.

## Verbatim Lean 4 Declarations (`DairykoEntropy`, standard axioms only)

```lean
noncomputable def lapEig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) : ℝ :=
  (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (Fintype.equivOfCardEq (Fintype.card_fin n) i)
noncomputable def rhoEig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) : ℝ :=
  lapEig G i / (2 * (G.edgeFinset.card : ℝ))
noncomputable def graphVNEntropy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ := vonNeumannEntropy (rhoEig G)
noncomputable def graphRenyiEntropy {n : ℕ} (α : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ := renyiEntropy α (rhoEig G)
noncomputable def graphMinEntropy {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ := minEntropy (rhoEig G)
theorem main_conjecture1_3_trees {n : ℕ} (hn : 3 ≤ n) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    (∀ α : ℝ, 0 < α → α ≤ 2 →
      (graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α T ∧
        (graphRenyiEntropy α (starGraph n) < graphRenyiEntropy α T ↔ ¬Nonempty (T ≃g starGraph n))) ∧
      (graphRenyiEntropy α T ≤ graphRenyiEntropy α (pathGraph n) ∧
        (graphRenyiEntropy α T < graphRenyiEntropy α (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n)))) ∧
    (∀ k : ℕ, 2 ≤ k →
      (graphRenyiEntropy (k : ℝ) (starGraph n) ≤ graphRenyiEntropy (k : ℝ) T ∧
        (graphRenyiEntropy (k : ℝ) (starGraph n) < graphRenyiEntropy (k : ℝ) T ↔ ¬Nonempty (T ≃g starGraph n))) ∧
      (graphRenyiEntropy (k : ℝ) T ≤ graphRenyiEntropy (k : ℝ) (pathGraph n) ∧
        (graphRenyiEntropy (k : ℝ) T < graphRenyiEntropy (k : ℝ) (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n)))) ∧
    ((graphMinEntropy (by omega) (starGraph n) ≤ graphMinEntropy (by omega) T ∧
        (graphMinEntropy (by omega) (starGraph n) < graphMinEntropy (by omega) T ↔ ¬Nonempty (T ≃g starGraph n))) ∧
      (graphMinEntropy (by omega) T ≤ graphMinEntropy (by omega) (pathGraph n) ∧
        (graphMinEntropy (by omega) T < graphMinEntropy (by omega) (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n))))
theorem main_conjecture3_3_ge_two_and_inf {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ α : ℝ, 2 ≤ α →
      graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α G ∧
      (graphRenyiEntropy α G = graphRenyiEntropy α (starGraph n) ↔ Nonempty (G ≃g starGraph n))) ∧
    (graphMinEntropy (by omega) (starGraph n) ≤ graphMinEntropy (by omega) G ∧
      (graphMinEntropy (by omega) G = graphMinEntropy (by omega) (starGraph n) ↔ Nonempty (G ≃g starGraph n)))
theorem main_conjecture3_3_disproof_open_unit_interval :
    (∀ α : ℝ, 0 < α → α < 1 →
      ∃ k r : ℕ, 2 ≤ k ∧ 1 ≤ r ∧
        graphRenyiEntropy α (pineappleGraph k r) < graphRenyiEntropy α (starGraph (k + r))) ∧
    ((∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ → graphRenyiEntropy α (pineappleGraph 6 7) < graphRenyiEntropy α (starGraph 13)) ∧
     (∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ → graphRenyiEntropy α (pineappleGraph 5 8) < graphRenyiEntropy α (starGraph 13)) ∧
     (∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ → graphRenyiEntropy α (pineappleGraph 7 6) < graphRenyiEntropy α (starGraph 13)))
```

## Fidelity & Exact Scope Map

- **Conjecture 1.3 on trees (`StieltjesMaster`, `ForestMatching`, `PathGluedGTS`, `TreeExtremal`, `SubdivisionWalks`):** Fully proved for all `n >= 3` on `alpha in (0, 2]` (Theorem 1 Stieltjes + Csikvari GTS matching injection on `S(T)`), every integer `k >= 2` (Theorem 2 basepoint-safe cyclic-trace word expansion), and `alpha = inf` (`mu_1(P_n) < 4 <= Delta(T) + 1 <= mu_1(T)`). Non-integer `alpha in (2, inf)` for trees is not claimed.
- **Conjecture 3.3 & Conjecture 1.2 (`SimplexBall`, `MatrixTree`, `KirchhoffVariational`, `PineappleDisproof`, `RankOneUpdate`):** Fully proved for all connected graphs on `alpha in [2, inf]` (Theorem 3, self-contained Dairyko Thm 3.8 + simplex-ball optimization) and for all `alpha > 0` under Kirchhoff threshold `tau(G) >= (m/(n-1))^(n-1)` (Theorem 4, unconditionally covering trees, unicyclic, and bicyclic graphs `n >= 4`); disproved for every `alpha in (0, 1)` via `Pin(k, r)` (with concrete `n = 13` witnesses). General connected graphs and threshold graphs for arbitrary `n` on `[1, 2)` are NOT claimed. Theorem 5 proves exact rank-one Stieltjes formulas on `(0, 1)`, `= 1` (Holevo deficit), `(1, 2)` and Proposition 4.1 (`S(K_{2,3}+e) < S(K_{2,3})`).
- **Non-vacuity controls (`NonVacuity.lean`):** Verifies `K_{1,3} < P_4`, majorization-incomparability of `S_{2,2}` vs `P_6`, unicyclic `C_4`, `Pin(6,7)` phase transition across `(0, 1)` vs `[2, inf]`, and `K_{2,3}+e`.
