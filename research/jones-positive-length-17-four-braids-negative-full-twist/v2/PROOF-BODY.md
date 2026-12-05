### Finite coverage

Write $\Delta=\sigma_1\sigma_2\sigma_3\sigma_1\sigma_2\sigma_1$ and normalize $V_U=1$. The full twist $\Delta^2$ is pure and central. Thus $\widehat{b\Delta^{-4}}$ is a knot exactly when the permutation of $b$ is a four-cycle. Morton's writhe bound gives minimum HOMFLYPT $v$-degree at least $5-4+1=2$ for this closure, which in particular rules out the unknot.

For a simple positive braid, the sets $S$ and $F$ of possible first and last generators are the descent sets of the inverse permutation and permutation, respectively. Dehornoy's left greedy normal form uses exactly the adjacent pairs $x,y$ with $S(y)\subseteq F(x)$; reversal gives the right form with $F(x)\subseteq S(y)$. The traversals include all 23 nonidentity simples and all sequences of total length 29, filtering by four-cycle. One shards on the first factor, the other on the last. An independent count uses inclusion–exclusion on the initial atoms and their least common multiples, retaining the permutations.

### Exact exclusion

At writhe five a unit Jones polynomial requires the uncorrected Kauffman bracket to have value $(-A^3)^5$ in every field at every invertible choice of $A$. Expand crossings by $R_i=A I+A^{-1}E_i$ and $R_i^{-1}=A^{-1}I+A E_i$, with loop value $\delta=-A^2-A^{-2}$. The left scan evaluates the resulting product in the 14-dimensional planar matching algebra at $A=2$ modulo $1{,}000{,}000{,}007$. The right scan uses link-state blocks and their weighted closure trace at $A=3$ modulo $2{,}147{,}483{,}647$. Each scan covers 4,709,831,964 positive braid elements, 2,146,600,620 of which have knot closure. Neither finds any agreement with the necessary unit value. A modular mismatch is an exact rejection, not a probabilistic estimate. These are braid counts, not counts of isotopy types.

### A member beyond the published census and three-braid theorem

Use digits $1,2,3$ for positive generators and $a=\sigma_1^{-1}$, $d=\sigma_2^{-1}$. The knot presented by $(ada)^3\,3\,da\,3^{15}$ has a 27-crossing braid diagram. Multiplication by $\Delta^4$ yields $321\,123\,321\,1\,1323\,3^{15}$, a positive word of length 29. Its exact HOMFLYPT polynomial has extremal $v$-degrees 2 and 8 and a term $-v^6z^{24}$. Morton's bounds require at least four Seifert circles and at least $24+4-1=27$ crossings in any diagram. A closed braid with $n$ strands has $n$ Seifert circles, so the crossing number and braid index are exactly 27 and four.

### The length-17 corollary

For $b_1$ positive of length 17 the conclusion for $\widehat{b_1\Delta^{-2}}$ follows by taking $b=b_1\Delta^2$. [Version 1](https://doi.org/10.5281/zenodo.24862208) independently computed this case on 5 December 2026. The conclusion already follows from [Tuzun and Sikora's opening theorem (7 September 2018)](https://arxiv.org/abs/1809.02285v1): a cyclic rotation allows cancellation of three letters against the negative twist, leaving a diagram of at most 23 crossings, and Morton's bound gives nontriviality. See the PDF for the shortening and the algebraic details of both scans.

Reproduction: the certificates archive includes all 46 shard receipts, witness coefficients, exact control tests and a deterministic rebuild script. The separate red-team replay reproduced the receipts and used a second HOMFLYPT skein check on the witness. No human expert review or Lean verification has been completed.
