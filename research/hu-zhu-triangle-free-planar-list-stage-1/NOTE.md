# A nine-vertex counterexample to Hartke et al.’s boundary list-coloring theorem (arXiv:2609.00280v1, Theorem 8)

Tomás Correia · 7 December 2026

**Proposition.** The plane graph and lists below satisfy the hypotheses of Theorem 8 as stated in arXiv:2609.00280v1, but the graph obtained by deleting the edges of the precolored path has no proper list coloring. [Hartke et al., Definitions 3, 5 and 6, and Theorem 8](https://arxiv.org/pdf/2609.00280v1#page=2)

**Construction.** Let $P=p_1p_2p_3p_4$. Take the disjoint cycle $abcdza$ and add the edges $p_1a,p_2b,p_3c,p_4d$. Draw $p_1,p_2,p_3,p_4$ at $(0,0),(2,0),(4,0),(6,0)$, and draw $a,b,c,d$ directly above them at height 2. Draw $z$ at $(3,4)$, and draw every edge as a straight segment. The outer boundary is $p_1p_2p_3p_4dza p_1$ and the interior vertices are $b,c$.

| Vertices | Lists |
| --- | --- |
| $p_1,p_3$ | $\{3\}$ |
| $p_2,p_4$ | $\{4\}$ |
| $a,c$ | $\{1,2,3\}$ |
| $b,d$ | $\{1,2,4\}$ |
| $z$ | $\{1,2\}$ |

**Validity.** The drawing has no crossing, and the graph is triangle-free. The four singleton lists give a proper coloring of the induced path $P$. The set of interior vertices with lists of size three is $\{b,c\}$ and induces one edge, so the distance requirement between components is vacuous. All list sizes meet Definition 5. For Definition 6, $z$ is the only vertex with a two-element list. It is adjacent only to $a,d$, so there is no bad edge and, with $|V(P)|=4$, no bad vertex. The only 4-cycles are $p_1p_2ba p_1$, $p_2p_3cb p_2$, and $p_3p_4dc p_3$. Each contains two singleton-list vertices. Thus none is a bad, worse, or worst 4-cycle. Remark 7 adds no condition here because $P$ has four vertices and its two consecutive boundary neighbors outside $P$ have three-element lists.

**Noncolorability.** In any coloring of $G-E(P)$, the four singleton lists exclude the third color at $a,b,c,d$, respectively. The remaining five vertices would give a proper coloring of $abcdza$ with the two colors 1 and 2. Alternating these colors around a cycle of odd length is impossible.

**Scope.** This example refutes the boundary theorem as written. The paper derives Theorem 4, its 15-sparse $(3,4)$-list result, from Theorem 8. This exposes a gap in that route to Theorem 4, whose hypotheses exclude the singleton and two-element lists used here. The same size restriction in Hu and Zhu's Conjecture 1 leaves the original conjecture open on the evidence of this probe. [Hartke et al., Theorems 4 and 8](https://arxiv.org/pdf/2609.00280v1#page=2) · [Hu and Zhu, Conjecture 1](https://arxiv.org/html/1910.12480v3)

**Verification.** Run `nice -n 10 python3 -B code/verify_obstruction.py` from the directory containing this note. The script checks the drawing, the list hypotheses and the residual cycle. It also checks two reverse unit propagation steps from an independently reconstructed 18-variable, 36-clause CNF. A separate DPLL solver and direct vertex-color enumeration agree on this instance. The construction and code were prepared with OpenAI Codex on 7 December 2026. Verification used Python 3.14.4 and the argument above. Independent human review and Lean verification are pending.

To check the package and replay the independent enumeration from this directory:

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/verify_obstruction.py
nice -n 10 python3 -B code/redteam1_check.py
```

OpenAI Codex also assisted the independent machine review and prepared this edition. The separate enumeration checks all 162 candidate color selections and finds zero proper colorings.

## References

- Stephen G. Hartke, Yupei Li, Joseph Pappe, Fares Soufan, Lin Tian and Zimu Xiang, *List coloring C₃-free planar graphs with a sparse matching of restricted lists*, 31 August 2026, pp. 2–3, Definitions 3, 5 and 6, Remark 7, and Theorems 4 and 8. [arXiv:2609.00280v1](https://arxiv.org/pdf/2609.00280v1#page=2)
- Jianzhang Hu and Xuding Zhu, *List colouring triangle free planar graphs*, version 3, 3 March 2024, Conjecture 1. [arXiv:1910.12480v3](https://arxiv.org/html/1910.12480v3)

The note is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The checker code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
