# Disproof of the Cranston-West MED Decomposition Conjecture

**Author:** Tomás Correia (Independent Researcher, Delft, The Netherlands; ORCID `0009-0002-4052-0142`; `research@tomdco.com`)
**Target Conjecture:** Daniel W. Cranston and Douglas B. West, *Classes of 3-Regular Graphs That Are (7, 2)-Edge-Choosable*, *SIAM Journal on Discrete Mathematics* **23(2)** (2009), 872-881 (`doi:10.1137/080716335`, `arXiv:0806.1348v1`), **Conjecture 9** (Section 3, p. 10).
**Outcome:** Complete Disproof (3-connected simple 3-regular counterexamples of every even order $n \ge 22$, exact triangle-covering dichotomy, global minimality and uniqueness of $G_{22}$, complete classification of all $1{,}024$ partial truncations of the Petersen graph, and an infinite family of truncated Isaacs flower snarks).

## Overview of Results

A **MED decomposition** of a $3$-regular graph $G$ partitions $E(G)$ into a matching $G_1$, a union $G_2$ of vertex-disjoint even cycles, and a subgraph $G_3$ consisting of pairwise vertex-disjoint $6$-vertex double-stars whose combined set of leaves is an independent set in $G$ (Cranston and West, 2009, Definition 4). Conjecture 9 of Cranston and West asserted that every $2$-connected graph with maximum degree $3$ admits a MED decomposition.

We disprove Conjecture 9 even under the stronger hypothesis of $3$-connectivity and $3$-regularity:

1. **Triangle Exclusion Lemma (Lemma 1):** No vertex belonging to a triangle of a simple $3$-regular graph can be a center of any double-star component of $G_3$.
2. **Exact Triangle-Covering Dichotomy (Theorem 1):** If every edge of a simple $3$-regular graph $G$ has at least one endpoint in a triangle, then $G$ admits a MED decomposition if and only if $G$ is $3$-edge-colorable.
3. **Counterexamples of Every Even Order $n \ge 22$ (Theorem 2):** Starting from partial truncations of the Petersen graph at vertex covers of sizes $6, 7, 8$ (orders $22, 24, 26$) and inductively truncating all three vertices of a single triangle ($+6$ vertices) produces $3$-connected simple $3$-regular counterexamples of every even order $n \ge 22$.
4. **Global Minimality and Uniqueness of $G_{22}$ (Theorem 3):** Among all $2$-connected (bridgeless) triangle-covering simple $3$-regular graphs admitting no MED decomposition, the minimum order is $n = 22$, achieved uniquely up to isomorphism by the $3$-connected graph $G_{22} = \operatorname{Tr}_{S_6}(\mathrm{Pet})$.
5. **Exact Partial-Truncation Characterization for $\mathrm{Pet}$ (Theorem 4):** Using an off-center truncation lifting lemma (Lemma 3), a partial truncation $\operatorname{Tr}_S(\mathrm{Pet})$ ($S \subseteq V(\mathrm{Pet})$) admits a MED decomposition if and only if $S$ is not a vertex cover of $\mathrm{Pet}$ ($948$ admitting MED vs. $76$ failing MED across all $2^{10} = 1{,}024$ subsets).
6. **Truncated Isaacs Flower Snarks (Theorem 5):** For every odd $k \ge 5$ and every vertex cover $S \subseteq V(J_k)$ of the Isaacs flower snark $J_k$, $\operatorname{Tr}_S(J_k)$ is a $3$-connected simple $3$-regular counterexample (orders $8k+2$ for minimum vertex covers and $12k$ for full truncations).

## Repository Contents

- `paper.tex` / `paper.pdf`: Publication-ready 15-page LaTeX manuscript and compiled PDF.
- `verify/verify_cranston_west_med.py`: Self-contained exact Python verification suite (no external dependencies beyond the Python standard library).
- `VERIFICATION.md`: Detailed log and summary of all exact computational certifications.
- `METADATA.json`: Release metadata, bibliographic anchors, verified author contacts, and Zenodo fields.

## Reproducing the Verification and PDF

```bash
python3 verify/verify_cranston_west_med.py
pdflatex paper.tex && pdflatex paper.tex
```
