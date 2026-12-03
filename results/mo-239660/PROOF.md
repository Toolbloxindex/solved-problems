# The zero-one law fails at edge probability $\sqrt{\log n/n}$

The binomial random graph with edge probability $p=\sqrt{\log n/n}$ does not obey the first-order zero-one law. One fixed sentence has probabilities bounded away from both zero and one as $n$ tends to infinity. The official LeftToSolve checker verified the estimates in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/239660)

The sentence says that there exist three distinct vertices such that every vertex outside them is adjacent to at most one of the three. Call an unordered triple with this property good and let $Z$ count the good triples. For a fixed triple, independence of the edges to each outside vertex gives

$$
\Pr(\text{good})=(1-3p^2+2p^3)^{n-3}=n^{-3}(1+o(1)),
$$

since $np^2=\log n$ and $np^3\to0$. Thus $\mathbb E Z\to1/6$, which bounds $\Pr(Z>0)$ away from one by the union bound.

For two triples, let $m$ be the size of their union and $k=6-m$ the size of their intersection. An outside vertex must avoid being adjacent to both members of any of the $6-\binom{k}{2}$ distinct pairs occurring in either triple. There are at least $m$ such pairs for $0\le k\le3$. For that vertex the probability of satisfying the constraints is at most $1-mp^2+O(p^3)$: the pair events each have probability $p^2$ and intersections of distinct pair events require at least three edges. The constant in this estimate can be uniform because there are at most six pairs. The constraints for the $n-m$ outside vertices are independent, and ignoring any remaining constraints gives an upper bound of order $n^{-m}$ for the joint event. There are $O(n^m)$ ordered pairs of triples with union of size $m$. Summing over the four possible values of $m$ shows $\mathbb E Z^2$ is bounded independently of $n$.

Apply Cauchy–Schwarz to $Z$ times the indicator of $Z>0$. It gives $\Pr(Z>0)\ge (\mathbb E Z)^2/\mathbb E Z^2$, which is bounded below by a positive constant. The probability of the fixed sentence therefore tends to neither zero nor one. This proves failure of the zero-one law.
