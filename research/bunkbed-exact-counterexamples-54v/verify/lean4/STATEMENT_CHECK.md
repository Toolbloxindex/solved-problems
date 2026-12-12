# Statement Check: Exact Uniform Bunkbed Counterexamples `H54` (54v) & Planar `P57` (57v)

Target: Kasteleyn's Bunkbed Conjecture (1985) and Tomás Correia (2026), *"Exact Uniform Counterexamples to the Bunkbed Conjecture on 54 Vertices, 57 Planar Vertices, and 397 Vertices with Random Posts"* (`doi:10.5281/zenodo.25114707`, concept `10.5281/zenodo.25114706`). Formalizes the exact `p = 1/2` fixed-post uniform counterexamples `H54` (54 vertices, 130 edges, 3 posts) and planar `P57` (57 vertices, 131 edges, 3 posts), plus both cellular 76-face Euler planarity and an explicit crossing-free straight-line embedding of `P57` in `ℝ^2`.

## Verbatim Lean 4 Declarations (`Bunkbed54v`, 23 files, 1,878 LOC, 45 audited decls)

```lean
-- Bunkbed54v/Statements.lean (namespace Bunkbed)
theorem hConnected : (base H54).Connected
theorem three_posts (n : ℕ) : Nat.card {v : V n // Post v} = 3
theorem fixed_posts (G : Board n) (ω : Sample G) (v : V n) :
    (percolated G ω).Adj (v,true) (v,false) ↔ Post v
theorem hProbabilityGap : probability H54 true - probability H54 false =
    -44048346544912417043202761606423595644343 / 2^260
theorem pProbabilityGap : probability P57 true - probability P57 false =
    -188535583004119652535772314039030761360823 / 2^262

-- Bunkbed54v/Faces.lean & Drawing.lean (namespace Bunkbed.Planar)
theorem planar_certificate :
    G.Connected ∧ Nat.card G.Dart = 262 ∧
    (∀ x, (rotation x).Nodup ∧ ∀ y, y ∈ rotation x ↔ G.Adj x y) ∧
    Nat.card Faces = 76 ∧ (Fintype.card Vertex : ℤ) - Nat.card G.edgeSet + Nat.card Faces = 2

theorem Drawing.straight_line :
    Function.Injective point ∧
    (∀ e ∈ P57.edges, ∀ v, v ≠ e.1 → v ≠ e.2 → point v ∉ interior e) ∧
    (∀ e ∈ P57.edges, ∀ f ∈ P57.edges, e ≠ f → Disjoint (interior e) (interior f))
```

## Fidelity Map to Published Conjecture & Manuscript

- **Exact graphs & uniform `p = 1/2` percolation model (`Graphs.lean`, `Basic.lean`, `Statements.lean`):** `base` builds a literal Mathlib `SimpleGraph` on `V n = Fin (n+1) ⊕ Fin 3` (`hSize`: 54 vertices, 130 edges, `2^260` samples; `pSize`: 57 vertices, 131 edges, `2^262` samples; `edge_bijection` matches the edge list bijectively to `edgeSet`). `percolated G ω` fixes all three hub posts (`three_posts`, `fixed_posts`) and independently opens horizontal edges in each layer (`horizontal`, `selected_iff`); `probability G b` averages the indicator of `Relation.ReflTransGen (percolated G ω).Adj (pt n 0, true) (pt n n, b)` over all `Sample G`.
- **Sound transfer evaluation (`Reach.lean`, `Transfer.lean`, `Table.lean`, `Buffer.lean`, `EvalH.lean`, `EvalP.lean`, `Counts.lean`):** `transfer_sound` proves exact equality between the backward 203-state partition-table recurrence and the literal finite sum over all `2^(2m)` coin assignments; `Buffer.solve_count` and kernel-reduced `decide +kernel` checkpoints establish `hProbabilityGap` (`< 0`) and `pProbabilityGap` (`< 0`) with zero `native_decide`.
- **Dual planarity certificates for `P57` (`Rotation.lean`, `Faces.lean`, `Coordinates.lean`, `Segments.lean`, `Drawing.lean`):** `Planar.planar_certificate` verifies the combinatorial 76-face sphere rotation system (`57 - 131 + 76 = 2`), while `Planar.Drawing.straight_line` independently proves an explicit crossing-free straight-line geometric embedding in `ℝ^2`. (The auxiliary sparser witnesses `H54s`, `P57s` and the 397-vertex random-post counterexample `U397` are verified in `verify/verify_bunkbed_tiny.py`.)
- **Axiom & build audit (`Bunkbed54v/AxiomsCheck.lean`):** Clean rebuild (`1,280` jobs, 5m33s, zero warnings under `-DwarningAsError=true`, zero `sorry`, zero `native_decide`); `45/45` audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (or a proper subset).
