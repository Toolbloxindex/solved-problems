# A first-order zero-one law for stochastic block models

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/460186) (2023).

**Theorem.** Fix finitely many possible vertex labels, a distribution $p$ on them, and a symmetric matrix $W$ of edge probabilities in $[0,1]$. Sample the labels independently, then sample the unordered edges independently conditional on the labels, with probability $W_{ij}$ for a pair of labels $i,j$. Every fixed first-order graph sentence has limiting probability zero or one as the number of vertices tends to infinity. The result includes zero prior probabilities and deterministic edge probabilities.

## Proof

### Admissible requests

For a fixed integer $r$, consider all requests to add a fresh vertex to an ordered list of at most $r$ distinct vertices. Each request specifies the new label and the desired edge or nonedge to each listed vertex. A request is admissible if the new label has positive probability and each desired edge choice has positive conditional probability with the existing labels.

Let $\eta>0$ be a lower bound for all positive prior weights and positive edge or nonedge weights. These weights form a finite nonempty set. Conditional on the labels of the listed vertices, each other vertex realizes an admissible request with probability at least $\eta^{r+1}$. These trials are independent, since they use distinct fresh labels and distinct edges. For a list of length $d$, the failure probability is at most $(1-\eta^{r+1})^{n-d}$. There are at most a fixed constant times $n^r$ requests on $n$ vertices. Their union has failure probability tending to zero. Outcomes of positive probability also use only labels and edge choices of positive weight.

### Matching sentences of bounded rank

Compare two positive-probability labeled graphs in which every admissible request of length at most $r$ is realized. In an $r$-round back-and-forth game, maintain equal labels, equalities, and adjacencies between the matched vertices. A repeated vertex is matched by its earlier partner. A fresh vertex specifies an admissible request on the other side because its label and all its actual incident edge choices have positive weight, and the already matched labels agree. The request supplies the required fresh match. The same argument works whichever graph is chosen first in a round.

Thus the two graphs agree on every first-order graph sentence of quantifier rank at most $r$, even after the labels are forgotten. For large sizes such outcomes exist because their probability tends to one. Their common truth value fixes the limiting probability for each sentence of rank at most $r$. Taking $r$ to be the rank of the sentence proves the claim.

[Source problem](https://mathoverflow.net/questions/460186)

## Lean statements

- `OMA.S_mo_460186.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-460186/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-460186/proof.lean).
