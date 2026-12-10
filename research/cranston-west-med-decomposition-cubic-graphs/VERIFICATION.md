# Exact Computational Verification Report

**Script:** `verify/verify_cranston_west_med.py`
**Dependencies:** Python 3 standard library only (`collections`, `itertools`, `math`, `time`).
**Arithmetic:** 100% exact graph combinatorics (zero floating-point approximations, zero randomized heuristics).
**Run Command:** `python3 verify/verify_cranston_west_med.py`
**Exit Status:** `0` (all assertions pass 100%, runtime ~21s).

## Certified Verification Suite Summary

| Check | Description | Certified Result |
|---|---|---|
| `[PASS 1a]` | Petersen graph control (Cranston & West Fig. 1, 10v) | 3-connected (`45/45` pairs), non-3-edge-colorable, verified MED witness (`|M_c|=1`, `|G1|=2`, `G2=[C_8]`) |
| `[PASS 1b]` | Example 10 control ($G^*$, 16v bridged cubic graph) | Non-bridgeless, certified `0` MED decompositions by exhaustive solver |
| `[PASS 1c]` | Positive controls ($K_4, K_{3,3}, Q_3, \operatorname{Tr}(K_4)$) | All 3-connected, 3-edge-colorable, verified MED witnesses; $\operatorname{Tr}(K_4)$ (12v) is triangle-covering with `0` valid double-stars and admits MED ($G_3 = \emptyset$) |
| `[PASS 2a]` | Exhaustive small cubic graph census ($n \in \{4, 6, 8, 10\}$) | Connected simple cubic counts `(1, 2, 5, 19)`; bridgeless counts `(1, 2, 5, 18)`; bridgeless non-3-edge-colorable counts `(0, 0, 0, 1)`, unique 10v graph certified isomorphic to Petersen |
| `[PASS 2b]` | Petersen independence & uniqueness of $G_{22}$ | $\alpha(\mathrm{Pet}) = 4$ with exactly `5` maximum independent sets; all `5` minimum vertex-cover truncations certified mutually isomorphic to $G_{22}$ |
| `[PASS 3a]` | Minimal counterexample $G_{22} = \operatorname{Tr}_{S_6}(\mathrm{Pet})$ | 22v, 33e, 3-connected (`231/231` vertex pairs), 6 disjoint triangles covering all edges, `0` valid double-stars, `0` proper 3-edge-colorings, and `0` MED decompositions by an independent exhaustive MED solver (not invoking Lemma 1) |
| `[PASS 3b]` | Full truncation $\operatorname{Tr}(\mathrm{Pet})$ (30v) | 30v, 45e, 3-connected (`435/435` vertex pairs), all 30 vertices in 10 disjoint triangles, `0` valid double-stars, `0` proper 3-edge-colorings, and `0` MED decompositions by independent solver |
| `[PASS 4]` | Complete $2^{10} = 1{,}024$ Petersen partial-truncation audit | Exact partition into `76/76` vertex covers (`0` MED) and `948/948` non-vertex-covers (all `948` verified MED witnesses, including all `637/637` proper partial truncations with $1 \le |S| \le 5$ and all `205/205` non-covers at $|S|=6$) |
| `[PASS 5a]` | Complete inductive $+6$ family ($n = 22, 24, \dots, 60$) | All `20` even orders certified 3-connected (`17,730` vertex pairs checked in total), triangle-covering, `0` valid double-stars, and `0` proper 3-edge-colorings |
| `[PASS 5b]` | Auxiliary constructions (28v, 30v vertex covers; 32v $+4$ step) | Certified 3-connected, triangle-covering, `0` valid double-stars, and non-3-edge-colorable |
| `[PASS 6]` | Isaacs flower snarks $J_5, J_7, J_9$ and truncations | $J_5$ (20v), $J_7$ (28v), $J_9$ (36v) certified 3-connected & non-3-edge-colorable; $\operatorname{Tr}_{S_{\min}}(J_k)$ (42v, 58v, 74v), $\operatorname{Tr}_S(J_5)$ (50v), and $\operatorname{Tr}(J_k)$ (60v, 84v, 108v) certified 3-connected over all vertex pairs, triangle-covering, `0` valid double-stars, with direct `0` 3-edge-coloring certification on $J_5$ truncations (42v, 50v, 60v) |

## Complete Subset Census for $\operatorname{Tr}_S(\mathrm{Pet})$

- $|S| = 0$ ($n = 10$): `0` vertex covers (`0` MED), `1` non-cover (MED verified)
- $|S| = 1$ ($n = 12$): `0` vertex covers (`0` MED), `10` non-covers (MED verified)
- $|S| = 2$ ($n = 14$): `0` vertex covers (`0` MED), `45` non-covers (MED verified)
- $|S| = 3$ ($n = 16$): `0` vertex covers (`0` MED), `120` non-covers (MED verified)
- $|S| = 4$ ($n = 18$): `0` vertex covers (`0` MED), `210` non-covers (MED verified)
- $|S| = 5$ ($n = 20$): `0` vertex covers (`0` MED), `252` non-covers (MED verified)
- $|S| = 6$ ($n = 22$): `5` vertex covers (`0` MED), `205` non-covers (MED verified)
- $|S| = 7$ ($n = 24$): `30` vertex covers (`0` MED), `90` non-covers (MED verified)
- $|S| = 8$ ($n = 26$): `30` vertex covers (`0` MED), `15` non-covers (MED verified)
- $|S| = 9$ ($n = 28$): `10` vertex covers (`0` MED), `0` non-covers
- $|S| = 10$ ($n = 30$): `1` vertex cover (`0` MED), `0` non-covers

## Manuscript Hygiene Verification (v2.0)

- `pdflatex paper.tex` (three passes): clean compilation, `16` pages (`432,229` bytes, SHA-256 `c88df54c657046d332169068aaf7e007d2ab8480d7c2b35e1a49141358ea6db5`), `0` Overfull `\hbox`, `0` `hyperref` warnings, `0` undefined references/citations.
- Automated LaTeX typesetting, style, and citation hygiene check on `paper.tex`: `PASS` (`0` errors, `0` warnings).
- End-to-end Lean 4.33.1 verification report: see [`verify/lean4/VERIFICATION.md`](verify/lean4/VERIFICATION.md) and [`verify/lean4/STATEMENT_CHECK.md`](verify/lean4/STATEMENT_CHECK.md).
