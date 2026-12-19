# Explicit Finite-Degree Bounds for the Strong Chromatic Index of General and Bipartite Graphs

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142))

## Overview

The strong chromatic index $\chi'_s(G) = \chi(L(G)^2)$ of a finite simple graph $G$ is the minimum number of induced matchings partitioning $E(G)$. While asymptotic progress on the Erdős-Nešetřil and Brualdi-Quinn conjectures applies only above unspecified huge degree thresholds, explicit unrestricted bounds at small and moderate finite maximum degree $\Delta$ have remained much weaker ($21$ at $\Delta = 4$, $37$ at $\Delta = 5$, $57$ at $\Delta = 6$, and $2\Delta(\Delta - 1)$ for $\Delta \ge 7$).

This paper establishes two completely explicit, self-contained, threshold-free upper bounds (relying on zero unrefereed external preprints as proof steps), together with structural reductions and sharp transfer barriers:

1. **Theorem 1 (General graphs, every $d \ge 5$):**
   $$\chi'_s(G) \le \min\bigl\{2d^2 - 3d + \mathbf{1}_{d \le 16},\; \lfloor 191 d^2 / 100 \rfloor\bigr\}.$$
   This improves unrestricted records to **$36$** at $d = 5$ (vs. Zang 2015's $37$), **$55$** at $d = 6$ (vs. Wang `arXiv:2609.33945`'s $57$), **$78$** at $d = 7$ (vs. $84$), removes the girth-$5$ restriction from Zang's $2d^2 - 3d + 2$, drops to **$2d^2 - 3d$** on $17 \le d \le 33$ via simultaneous reserved stars, four-resource rounding, and two-round deterministic precoloring, and achieves **$\lfloor 1.91 d^2 \rfloor$** uniformly from $d = 34$ onward via a minimum-degree $4$-cycle density count and a direct log-derivative bin-occupancy lower-tail bound under negative association.
2. **Theorem 2 (Bipartite graphs, every $a, b \ge 2$ and symmetric $d \ge 4$):**
   $$\chi'_s(G) \le 2ab - 2a - 2b + 4, \qquad \chi'_s(G) \le \min\bigl\{2d^2 - 4d + 4,\; \lfloor 19 d^2 / 10 \rfloor\bigr\} \;\;(d \ge 4).$$
   Proved via an elementary middle-column degeneracy lemma plus $95$ exact rational LLL bands from $d = 39$, this establishes the first unrestricted bipartite bounds **$20, 26, 34, 52, 74$** for $(4, 4), (4, 5), (5, 5), (6, 6), (7, 7)$ and **$\lfloor 1.90 d^2 \rfloor$** uniformly for all $d \ge 39$.
3. **Theorem 3 (Small-degree reductions & exact Kempe-transfer barrier):** Vertex-minimal reductions at $K = 2d^2 - 3d$ ($4 \le d \le 7$), a closed-neighborhood partition bound $2d^2 - 4d + 4$ (even non-bipartite, giving $20$ at $d = 4$), and depth-$4$ bipartite edge balls forcing **exactly $2(d - 1)$** single-component exterior Kempe two-color transfers ($6, 8, 10, 12$ for $d = 4, 5, 6, 7$).

## Contents

- `paper.tex` / `paper.pdf`: 12-page standalone `amsart` manuscript.
- `verify/replay.sh`: One-command standalone zero-float, zero-solver Python 3.10+ verification suite (8 modules, including an independent clean-room verifier).
- `REPLAY.md`: Step-by-step reproduction guide.

## Reproducibility

```bash
bash verify/replay.sh
```
