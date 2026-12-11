# Lean 4.33.1 Formalization Blueprint: Unbounded `EF1_outer` Alternations and Exact Minimum Order 8

**Target Toolchain:** `leanprover/lean4:v4.33.1` + matching Mathlib release (zero `sorry`, zero `native_decide`, zero custom axioms; strictly `[propext, Classical.choice, Quot.sound]`, compiled with `-DwarningAsError=true`).
**Status:** Blueprint only (not yet compiled; do not invoke `lake build` during manuscript preparation).
**Upstream Compatibility:** Extends the verified `ChenZwickerEF1` library (`doi:10.5281/zenodo.25053334`) by reusing its core graph-fair-division predicates while adding general `G_k`, cherry obstructions, cherry-free `n = m - 2`, and the finite `<= 7`-vertex census kernel.

---

## 1. Module Architecture (`ChenZwickerEF1Unbounded/`)

| Module | Est. LOC | Purpose & Key Declarations |
| --- | ---: | --- |
| `Defs.lean` | ~380 | Shared `IsConnected`, `IsOuter`, `ConnectedAllocation`, `StrictAllocation`, `MonotoneVal`, `AdditiveVal`, `IsEF1Outer`, `IsPlainEF1`, `Spectrum`, `NoBlockCount`, `TerminalThreshold`, `IsUnimodal`, `IsCherry`. |
| `Foundations.lean` | ~320 | `greedy_growth_ef1_outer` (Lemma 2.5), `spanning_supergraph_mono` (Lemma 2.6), `terminal_threshold_nm1` (Lemma 2.7), and monotone min-max equivalence (`ef1_outer_iff_minmax`). |
| `GraphGk.lean` | ~450 | Parametric `SimpleGraph (Fin (4 * k))` for `G_k` (`k >= 1`), `Gk_card_edges : (Gk k).edgeFinset.card = 4 * k^2 - 3 * k + 2`, `Gk_connected`, split partition `(K, I)`, explicit isomorphisms `G1_iso_K13` and `G2_iso_G8Plus`, and the exact 3-edge matching lemma `Gk_matching_Hj_Dj`. |
| `GkImpossibility.lean` | ~420 | Theorem 1.1 Part 1: `Gk_even_no_plain_ef1` (Case 1A `j = k - 1` via `w = 1`, Case 1B `0 <= j <= k - 2` via `w^{(k,j)} in {0, 1, 3}` and shortest-path deprivation pigeonhole). |
| `GkConstructive.lean` | ~650 | Theorem 1.1 Parts 2 and 3: executable fuel-bounded greedy step functions `gkOddStep` and `gkTailStep`, inductive loop invariants `(I1)-(I4)` (`GkOddState.Invariants`), `Gk_odd_yes_cm_ef1_outer`, and `Gk_tail_yes_cm_ef1_outer`. |
| `CherryObstruction.lean` | ~360 | Strengthened Theorem 1.2: `cherry_regime1_no_plain_ef1` (binary weights of sum `2n`) and `cherry_regime2_no_plain_ef1` (`{2, 3}` weights defeating plain connected EF1 without outer restriction). |
| `CherryFreeNm2.lean` | ~340 | Self-contained Theorem 1.3: `cherry_free_nm2_cm_ef1_outer` (Case 1 disjoint edges, Case 2 adjacency `v1 ~ v2` and neighbor `y3` of `v3`). |
| `SmallGraphsCM.lean` | ~700 | Constructive CM proofs for Theorem 1.4: `three_sun_n3_cm`, `realloc4_helper` (Lemma 5.1), `G7_minus_n4_cm` (Prop. 5.2), `G7_minus_n3_cm` (Prop. 5.3), and `S222_n4_cm` (Prop. 5.4). |
| `SmallGraphsCensus.lean` | ~850 | Finite order `<= 7` closure: certified graph list (996 connected graphs on `Fin m`, `1 <= m <= 7`), isomorphism-completeness certificate, Held-Karp traceability certificates (852 graphs), bipolar-ordering certificates (44 cherry-free graphs), spanning-embedding certificates (`G7^- -> G7^+`, `S(2,2,2) -> 5 supergraphs`), and kernel-checked integer plain-EF1 certificates for all 151 cherry-free `no`-pairs (268 cherry pairs handled directly by `CherryObstruction.lean`). |
| `Main.lean` | ~220 | Headline theorems `theorem_unbounded_alternations`, `theorem_cherry_plain_ef1`, `theorem_cherry_free_nm2`, `theorem_min_non_unimodal_order_8`, plus non-vacuity controls and `scripts/audit_axioms.lean`. |

Total estimated footprint: ~4,700 lines of Lean 4.33.1, zero `sorry`, zero `native_decide`.

---

## 2. Core Type Signatures

```lean
namespace ChenZwickerEF1Unbounded

abbrev Conn (G : SimpleGraph V) (S : Finset V) : Prop :=
  S = ∅ ∨ (G.induce (S : Set V)).Connected

def IsOuter (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ Conn G (S.erase x)

structure ConnectedAlloc (G : SimpleGraph V) (n : ℕ) where
  bundle : Fin n → Finset V
  conn : ∀ i, Conn G (bundle i)
  disj : Pairwise (fun i j => Disjoint (bundle i) (bundle j))
  cover : Finset.univ.biUnion bundle = Finset.univ

structure CMVal (V : Type*) [Fintype V] where
  val : Finset V → NNReal
  val_empty : val ∅ = 0
  mono : ∀ {X Y : Finset V}, X ⊆ Y → val X ≤ val Y

def IsEF1Outer (G : SimpleGraph V) (v : CMVal V) (A : ConnectedAlloc G n) : Prop :=
  ∀ i j : Fin n, v.val (A.bundle i) ≥ v.val (A.bundle j) ∨
    ∃ x ∈ A.bundle j, IsOuter G (A.bundle j) x ∧
      v.val (A.bundle i) ≥ v.val ((A.bundle j).erase x)

def IsPlainEF1 (G : SimpleGraph V) (v : CMVal V) (A : ConnectedAlloc G n) : Prop :=
  ∀ i j : Fin n, v.val (A.bundle i) ≥ v.val (A.bundle j) ∨
    ∃ x ∈ A.bundle j, v.val (A.bundle i) ≥ v.val ((A.bundle j).erase x)

end ChenZwickerEF1Unbounded
```

---

## 3. Verification Strategy & Kernel-Safety Guardrails

1. **Zero `native_decide`:** Every finite computational check (the 151 cherry-free `no`-pairs on `m <= 7`, the 852 Hamiltonian paths, the 44 bipolar orderings, and the 6 spanning-subgraph embeddings) must be verified by kernel reduction (`decide` on `Bool` evaluators with proved soundness bridges `checkPlainEF1No_sound`, `checkHamPath_sound`, `checkBipolar_sound`, `checkSpanningEmb_sound`) rather than `native_decide`, avoiding `Lean.ofReduceBool`.
2. **Avoid enumerating 996 graph isomorphisms blindly inside the kernel:** Structure `SmallGraphsCensus.lean` around an inductive completeness proof on `m = 1..7` using canonical-form decidability, or split order `m = 7` into chunks by `(edge_count, degree_sequence)` so each chunk reduces in `< 5` seconds inside `lean`. Note that for orders `1..6`, unimodality is 100% analytical (`CherryObstruction` + `CherryFreeNm2`), so the finite census is needed only for the exact `Spec_CA = Spec_CM` classification and the `m = 7` non-unimodality closure!
3. **Reuse `Igarashi2023` traceability axiom vs. explicit finite proof:** Notice that for `m <= 7`, every traceable graph has a Hamiltonian path `P_m` (`m <= 7`) as a spanning subgraph! By Lemma 2.6 (`spanning_supergraph_mono`), we do NOT even need to formalize Igarashi's general Sperner/Simmons-Su rounding theorem for `CM` valuations: on `P_m` (`m <= 7`) under **common monotone** valuations, a 15-line greedy left-to-right sweep (or Lemma 2.5 initialized at singletons along `P_m`, or standard moving-knife/prefix sweep on a path for common monotone valuations) proves `Spec_CM(P_m) = <YES>` directly with zero external theorems! That makes the ENTIRE Theorem 1.4 proof 100% self-contained from first principles in Lean 4!
4. **Shortest-path extraction in `GkImpossibility.lean`:** Use `SimpleGraph.Walk.exists_isPath_of_reachable` combined with `Nat.find` on walk lengths between distinct vertices of `A_i ∩ H_j` inside `G_k[A_i]`. Minimality immediately forces all internal vertices outside `H_j`, cleanly closing Case 1B.
5. **Loop invariants `(I1)-(I4)` in `GkConstructive.lean`:** Package the algorithm state into a structure `GkOddState k r v` carrying `B : Fin (2*r+1) -> Finset (Fin (4*k))`, `U : Finset (Fin (4*k))`, and proofs of `(I1)-(I4)` plus the `EF1_outer` step history needed for Lemma 2.5. Termination follows by structural induction on `U.card`.
6. **Non-vacuity controls (`Main.lean`):** Include explicit kernel-checked controls:
   - `G1_is_K13` and `G2_is_G8Plus`,
   - `G3_edge_count : (Gk 3).edgeFinset.card = 29`,
   - `G3_spectrum_alternates_3_times`,
   - `gi116_n3_outer_witness_max3` (`[1,2,3,0,2,3,0]` blocks `EF1_outer`) and `gi116_n3_plain_witness` (`[3,5,11,5,4,13,5]` blocks plain `EF1`).
