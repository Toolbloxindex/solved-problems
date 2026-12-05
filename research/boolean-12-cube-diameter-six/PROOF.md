# Every subset of the Boolean 12-cube of Hamming diameter exactly 6 partitions into at most 13 parts of Hamming diameter at most 5

## Result

**Theorem.** Every subset of the Boolean 12-cube of Hamming diameter exactly 6 partitions into at most 13 sets of Hamming diameter at most 5.

## Source and scope

Günter M. Ziegler poses $\operatorname{Borsuk}(d;k)$ in §3 of his 2001 chapter. [Source](https://doi.org/10.1007/3-540-45506-x_12)

This settles the (12,6) instance of Ziegler’s 0/1-Borsuk question. The optimal number of parts and the diameter-eight case in dimension 12 remain open here.

Batmanov and Voronov established the dimension-11 bound in Theorem 1 and Proposition 10. Their clique roots, trimming and cube isometries inform this proof. [arXiv:2504.01233v2](https://arxiv.org/abs/2504.01233v2)

Their [24 April 2026 dimension-12 experiment](https://github.com/igorbat/BorsukResearch/blob/c65aca081457d449c530371581b3d3c23aca1748/cpp_bool_cube_n10_n11_n12/experiments/v2_n12k6_5_1.cpp) targets 13 colors. McCammond and Ziegler treat centered configurations and the sufficiently large dimension regime. [Fixed-diameter preprint](https://web.math.ucsb.edu/~mccammon/papers/borsuk.pdf) The literature screen found no earlier proof of this exact bound.

The diameter-six proof and independent review were recorded on 5 December 2026. The earlier project result for diameter four was released that day at 15:27:23 UTC. [Diameter-four edition](https://doi.org/10.5281/zenodo.24866425)

## Proof

Write $d$ for Hamming distance. For a subset of diameter at most six, a proper coloring of the graph joining vertices at distance six gives the required partition. Distance-six edges lie within the two weight parities, so the color labels can be reused across parities. Cross-parity distances are odd and, in the given set, at most five. A parity part with no edge uses one color. In any other parity part, a translate by one of its vertices sends it to even parity; coordinate permutations and further isometries preserve distances.

**Root decomposition.** In a parity part containing an edge, if the distance-six graph contains a five-clique take any such clique as the root; no higher-clique exclusion is then imposed. Otherwise take a maximum clique of size $m\in\{2,3,4\}$; in this case no $(m+1)$-clique anywhere in the part is allowed. Normalize the chosen root by a cube isometry. The normalized roots below are words written as nonnegative integers in binary, with zeros padded to twelve bits.

- Size 2: `(0,63)`
- Size 3: `(0,63,455)`
- Size 4: `(0,63,455,504)`, `(0,63,455,729)`, `(0,63,455,1611)`, `(0,63,455,3591)`
- Size 5: `(0,63,455,729,874)`, `(0,63,455,729,1258)`, `(0,63,455,729,3147)`

Here is the exact finite completeness check for that table. For $m$ ordered vertices each column induces a split of the row labels, recorded as the smaller of its mask and complementary mask. A coordinate flip interchanges the two sides; a coordinate permutation reorders the columns. Thus after minimizing the sorted list of split masks over row permutations, equal signatures are equivalent to cube isometry of the unordered sets. There is one edge orbit. For $m=3,4,5$, normalize an $(m-1)$-clique first, then adjoin each word at distance six from all its members. No other words can extend it, and every $m$-clique arises this way. The support-set checker independently enumerates these extensions and compares the exact signature sets with the table. Every listed root contains zero and consists of even words. An isometry normalizing a root in the even parity part translates by an even word (the preimage of zero), hence sends the whole part to even parity.

**Coverage certificate for one root.** Fix the normalized root $R$, of size $m$, and let $D$ be the even words at distance at most six from every member of $R$; for $m<5$ omit words at distance six from *all* of $R$. Every input of this root case is contained in $D$. The membership CNF has one variable $p_x$ per $x\in D$, positive unit clauses for $R$, and the clause $\neg p_x\vee\neg p_y$ for each pair at distance above six.

Consider a certificate record with a set $A\subseteq D\setminus R$ of extra vertices. Form $E_A$ by retaining only the words in $D$ within distance six of every anchor in $R\cup A$. When $m<5$, also discard any word at distance six from all members of an $m$-clique in $R\cup A$. These omissions are sound: if all extra anchors are present, such a word in the input would either violate the diameter or complete a forbidden $(m+1)$-clique. Accordingly, every input containing $A$ is contained in $E_A$; no global exclusion is imposed for the size-five roots.

The certificate gives a proper 13-coloring of an explicit $C\subseteq E_A$. An uncolorable input either omits an anchor of $A$ or has a vertex in $E_A\setminus C$. Thus every counterexample would satisfy the clause

$$
  \bigvee_{a\in A}\neg p_a\quad\vee\quad\bigvee_{x\in E_A\setminus C}p_x.
$$

The same holds for every image under a checked group of cube isometries preserving $R$. Include all these clauses as inputs in the root's CNF. In record order, derive $\bigvee_{a\in A}\neg p_a$ and its images by reverse unit propagation: assuming all the extra anchors, earlier derived clauses exclude every member of $E_A\setminus C$ (or already contradict the assumption). At the final record $A=\varnothing$, the derived clause is empty. This rules out a counterexample for this root. Processing the nine roots exhausts both parity parts and proves the theorem.

## Verification

Machine-reviewed only. Two checkers independently reconstructed the nine cases and their finite certificates. DRAT-trim verified all nine reverse unit propagation traces. An independent AI review checked the written reduction. Human expert review and Lean formalization remain pending. The replay verifies 5,393 colorings, 214,551 contextual cuts and 210,703 reverse unit propagation additions.

## References

- Diameter-six statement by Tomás Correia. Original partition problem by [Karol Borsuk (1933)](https://doi.org/10.4064/fm-20-1-177-190).
- [Günter M. Ziegler, Coloring Hamming Graphs, Optimal Binary Codes, and the 0/1-Borsuk Problem in Low Dimensions (2001), §3](https://doi.org/10.1007/3-540-45506-x_12)
- [Igor Batmanov and Vsevolod Voronov, The Borsuk Problem for Subsets of the Vertices of the Boolean Cube in Dimensions 10 and 11 (25 November 2026), Theorem 1 and Proposition 10](https://arxiv.org/abs/2504.01233v2)
- [Jonathan P. McCammond and Günter M. Ziegler, The 0/1-Borsuk Conjecture Is Generically True for Each Fixed Diameter (6 April 2000), §7](https://web.math.ucsb.edu/~mccammon/papers/borsuk.pdf)
- [Tomás Correia, Boolean 12-cube diameter-four partition bound (5 December 2026)](https://doi.org/10.5281/zenodo.24866425)

## Credits and license

Günter M. Ziegler posed the low-dimensional 0/1-Borsuk question in 2001, following Karol Borsuk’s 1933 Euclidean partition problem. Tomás Correia is credited for this special-case statement.

OpenAI Responses API (GPT-6.2 Sol high) assisted the mathematical reduction, code, certificate checks and exposition. A separate session of the same model independently reviewed them on 5 December 2026. OpenAI Codex prepared this edition.

The diameter-six proof and independent review were recorded on 5 December 2026. The earlier project result for diameter four was released that day at 15:27:23 UTC. [Diameter-four edition](https://doi.org/10.5281/zenodo.24866425)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); checker code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). Bundled DRAT-trim retains its MIT licence.
