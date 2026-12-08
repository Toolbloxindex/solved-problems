# Base size two and Saxl common neighbours in primitive simple diagonal actions for n/3 < k ≤ n − 4n^(3/4) − 3⌈√(10n log n)⌉ and n ≥ 10⁷

In a specified growing range of factors, primitive simple diagonal actions have base size two and any two Saxl vertices share a neighbour.

## Result

Let $T$ be a nonabelian finite simple group of order $n\ge10^7$. Set $r=\lceil\sqrt{10n\log n}\rceil$, where $\log$ denotes the natural logarithm. If the integer $k$ satisfies $n/3<k\le n-4n^{3/4}-3r$, then every primitive simple diagonal action with socle $T^k$ has base size two, and every two vertices of its Saxl graph have a common neighbour.

## Source and scope

Aluna Rizzoli and Adam R. Thomas ask for the common-neighbour property for base-two primitive almost simple or diagonal groups. The theorem covers simple diagonal actions in the stated interval, including those with symmetric or alternating top groups. Huang's base-size classification already gives base size two there. The almost simple part and factor counts outside the ranges established in the literature remain open in general. [Conjecture 1.3, p. 2](https://arxiv.org/pdf/2609.01367v1#page=2) · [Huang, Theorem 1(ii)](https://arxiv.org/pdf/2303.14290v2#page=2)

## Proof

Represent the two vertices by diagonal cosets with representatives $1$ and $y=(y_1,\ldots,y_k)$. In a bipartite multigraph on two copies of $T$, put the edges $(t,t y_i^{-1})$ in colour $i$ for each coordinate $i$. A matching using every colour gives a tuple $x$ and its translate $xy^{-1}$, with each tuple having distinct entries. If both sets of entries have trivial holomorph stabilisers, Huang's criterion gives two bases and hence a common neighbour. [Huang, Lemma 2.15](https://arxiv.org/pdf/2303.14290v2#page=12)

Select $r$ matching edges first and reserve $r$ unmatched vertices on each side. The fixed-point bound for the holomorph makes it possible to choose them so that every nonidentity holomorph element sends some selected vertex to a reserved vertex. Every completion that avoids these reserves then has trivial stabilisers on both sides. [Huang, Corollary 2.14 and Lemma 3.3](https://arxiv.org/pdf/2303.14290v2)

With $m=k-r$ colours remaining, each has at least $m+4m^{3/4}$ available edges. Sample a set of vertices that retains at least $2\sqrt m$ edges of each colour inside and $m$ edges outside. The partial matching theorem leaves at most $\lfloor\sqrt m\rfloor$ colours to match inside the sample. The paper proves the sampling bound and the transfer back to the diagonal action. [Barát, Gyárfás and Sárközy, Theorem 2](https://arxiv.org/pdf/1505.01779v3#page=2) · [Munhá Correia, Pokrovskiy and Sudakov, §2.2](https://people.math.ethz.ch/~sudakovb/rainbow-matchings-short-proofs.pdf#page=13)

## Verification

Written proof with independent machine review and finite spot checks. Human expert review and Lean verification are pending.

## References

- Timothy C. Burness and Michael Giudici, *On the Saxl graph of a permutation group*. [Conjecture 4.5 and paragraph after Proposition 4.6 in the preprint](https://arxiv.org/pdf/1712.03688v2#page=14)
- Aluna Rizzoli and Adam R. Thomas, *Common neighbour conjectures for Saxl graphs fail at every base size*. [Conjecture 1.3, p. 2](https://arxiv.org/pdf/2609.01367v1#page=2) · [Table 1 and §7.3](https://arxiv.org/pdf/2609.01367v1#page=12)
- Hong Yi Huang, *Base sizes of primitive groups of diagonal type*. [Theorem 1(ii), Lemmas 2.9, 2.15 and 3.3, and Corollary 2.14](https://arxiv.org/pdf/2303.14290v2)
- Hong Yi Huang, *Bases for permutation groups and related problems*. [Theorem 5.6, p. 93](https://hongyihuang328.github.io/Thesis_final.pdf#page=107)
- János Barát, András Gyárfás and Gábor N. Sárközy, *Rainbow matchings in bipartite multigraphs*. [Theorem 2](https://arxiv.org/pdf/1505.01779v3#page=2)
- David Munhá Correia, Alexey Pokrovskiy and Benny Sudakov, *Short proofs of rainbow matchings results*. [Proposition 2.5 and §2.2](https://people.math.ethz.ch/~sudakovb/rainbow-matchings-short-proofs.pdf#page=13)

## Credits and license

Aluna Rizzoli and Adam R. Thomas posed Conjecture 1.3. OpenAI Codex (GPT-6 family) assisted the derivation, review, finite checks, drafting and release preparation. The author takes responsibility for the content as published.

[Text and PDF CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Replay code Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
