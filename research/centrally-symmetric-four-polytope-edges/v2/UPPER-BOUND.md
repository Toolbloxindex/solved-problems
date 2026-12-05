# An upper bound for centrally symmetric four-polytopes and the twelve-vertex maximum

Stage 1 candidate, 5 December 2026. AI-assisted; machine-reviewed only. Internal, not published.

**Abstract.** Let $F(n)$ be the maximum edge count of a centrally symmetric four-dimensional convex polytope with exactly $n$ vertices. For even $n\ge12$ we prove
$$F(n)\le \frac{7n^2}{16}-\frac n2-\frac{r(4-r)}4,$$
where $r=(n/2)\bmod4$. In particular the upper coefficient on the scale $n^2/2$ drops from the documented $15/16$ to $7/8$. The argument finds two distinct deficient pairs in each rank-two central Gale diagram on six antipodal pairs and transfers this obstruction to an extremal graph bound. An explicit integer configuration and exact edge verification give $F(12)=56$. The asymptotic optimum and the full function asked for by Alexander Barvinok remain undetermined.

## 1. Source and precise statement

Alexander Barvinok asks for $F(n)$ in [*Discrete Geometry*, Oberwolfach Report 3/2024](https://doi.org/10.4171/OWR/2024/3), p. 195, Problem 13. Barvinok–Novik [BN, Proposition 2.1](https://arxiv.org/abs/math/0611893) prove $F(n)\le15n^2/32$; Novik's [ICM survey, equation (10.1)](https://doi.org/10.4171/icm2022/43) records this upper bound and the lower bound $3n^2/8-O(n)$. See [LITERATURE.md](LITERATURE.md) for related prior work. The bound here applies to **all** centrally symmetric 4-polytopes, not just simplicial polytopes or points on a curve.

**Theorem 1.** If $P$ is a centrally symmetric convex four-polytope with $2m$ vertices, $m\ge6$, then
$$ f_1(P)\le 2\binom m2+2t_4(m) = \frac{7m^2}{4}-m-\frac{r(4-r)}4,$$
where $t_4(m)$ denotes the number of edges in the balanced complete 4-partite graph on $m$ vertices and $r=m\bmod4$.

**Theorem 2.** $F(12)=56$.

## 2. The local obstruction

Translate the symmetry center to the origin; it is interior, since $P$ is full dimensional. The pair of antipodal vertices $p,-p$ is never an edge. Say a pair of distinct antipodal pairs is **deficient** if not all four cross segments are edges.

For an upper bound we may perturb the antipodal representatives symmetrically so that every four representatives are linearly independent. In fact, this is a dense condition: each of the finitely many $4\times4$ determinants is a nonzero polynomial in the freely variable representatives. A functional exposing a vertex still does so for sufficiently small perturbations by finiteness and strict inequalities. For each edge $[x,y]$, take an exposing functional (identified with a vector) $c$ with $c\cdot(y-x)=0$. For perturbed endpoints $x',y'$ project $c$ orthogonally onto the perpendicular space to $y'-x'$. The projected vector tends to $c$, so the strict inequalities against all other vertices persist. A single sufficiently small perturbation preserves all vertices and edges simultaneously; adding edges can only remove deficiencies. Thus an obstruction established generically also obstructs the original polytope.

**Lemma 1.** In such a generic polytope, among any six antipodal pairs at least two different pairs of pairs are deficient.

**Proof.** First restrict to the hull of the chosen twelve vertices. All remain vertices and any original edge with both endpoints in this subset remains an edge, by restricting an exposing functional. The hull is 4-dimensional by genericity. Let $p_1,\dots,p_6$ be representatives and $B$ a $6\times2$ basis matrix for the kernel of the $4\times6$ matrix with columns $p_i$. Write $b_i\in\mathbb R^2$ for row $i$ of $B$. Every two rows of $B$ are independent: otherwise some $Bu$ with $u\ne0$ would vanish in those two coordinates, giving a nonzero dependence of the other four columns. In particular the row directions are distinct in the projective line. Relabel and change signs of representatives so that the rows are oriented with angles in a strictly increasing sequence in an interval of length less than $\pi$. Changing the sign of a representative changes the sign of the corresponding kernel row, so this orientation is harmless.

For any $u\in\mathbb R^2$ let $w_i=b_i\cdot u$, so $\sum_i w_i p_i=0$. Suppose all $w_i$ are nonzero, and for a block $J=\{i,j\}$ one has
$$W_J:=\sum_{k\in J}|w_k|\ \ge\ \sum_{k\notin J}|w_k|.$$
Then the segment joining $\operatorname{sgn}(w_i)p_i$ to $\operatorname{sgn}(w_j)p_j$ is not an edge. Otherwise a functional $c$ exposes these two vertices at common value 1 (the supporting value is positive because the origin is interior) and hence has $|c(p_k)|<1$ for every $k\notin J$, by testing both signs. Applying $c$ to the dependence gives $0=W_J+\sum_{k\notin J} w_k c(p_k)$, a contradiction to strict inequality on the complement. So $J$ is deficient.

Use the matching with blocks $J_1=\{1,2\}$, $J_2=\{3,4\}$, $J_3=\{5,6\}$. Their oriented row sums $s_1,s_2,s_3$ have strictly increasing directions in the same interval, because each sum lies strictly between the directions of its two summands. The identity
$$\lambda_1s_1-\lambda_2s_2+\lambda_3s_3=0,$$
with $\lambda_1=\det(s_2,s_3)$, $\lambda_2=\det(s_1,s_3)$, $\lambda_3=\det(s_1,s_2)$, has all $\lambda_a>0$. Take an index $a$ minimizing $\lambda_a$. Choose $u$ so all $b_i\cdot u$ have constant nonzero sign on each block and the three block signs are $(-,-,+)$ for $a=1$, $(+,+,+)$ for $a=2$, or $(-,+,+)$ for $a=3$. These three choices are possible: for all positive take the direction at the middle of the containing angular interval, and for the others take the linear form $b\mapsto\det(v,b)$ for $v$ in the corresponding gap between blocks (the angular interval has length less than $\pi$). Taking dot products with $u$, the $a$th summand has sign opposite to the other two, giving
$$\lambda_a W_{J_a}=\sum_{h\ne a}\lambda_h W_{J_h}\ge\lambda_a\sum_{h\ne a}W_{J_h}.$$
This matching therefore contains a deficient pair of pairs.

Now start the order at row 2 and move row 1 to the end with its sign reversed, i.e. change the sign of its representative. This is again an increasing order in an interval of length less than $\pi$. Applying the same reasoning with consecutive blocks in this order finds a deficiency among $\{2,3\},\{4,5\},\{6,1\}$. These have no block in common with the first matching. Both deficiencies in the restricted hull are deficiencies in the original polytope by edge inheritance. This proves the lemma. $\square$

## 3. Transfer to a graph and count

On the $m$ antipodal pairs put an edge precisely when the pair of pairs is **not** deficient. Call this simple graph $G$. Lemma 1 says that $G$ contains no $K_6-e$ as an ordinary (not necessarily induced) subgraph: every six vertices have at least two missing adjacencies. The antipodal map permutes the four cross edges in two orbits of size two, so a deficient pair contributes at most two edges to $P$; a nondeficient pair contributes four. Consequently
$$f_1(P)\le 2\binom m2+2|E(G)|.$$

**Lemma 2.** For $m\ge6$, every $K_6-e$-free graph on $m$ vertices has at most $t_4(m)$ edges (sharp among graphs).

**Proof.** If it has no $K_5$, use [Turán's theorem](https://doi.org/10.4064/cm-3-1-19-30). Otherwise fix a $K_5$; each outside vertex has at most three neighbors in it, since four or five would give a $K_6-e$ subgraph. Deleting the $K_5$ thus removes at most $10+3(m-5)=3m-5$ edges. For $m=6,7,8,9,10$ the crude bound $3m-5+\binom{m-5}{2}$ gives respectively $13,17,22,28,35$, at most $t_4(m)=13,18,24,30,37$, respectively. For $m\ge11$ apply induction after deletion and use
$$t_4(m)-t_4(m-5)\ge 15m/4-79/8 >3m-5;$$
this follows from $t_4(k)=3k^2/8-s(4-s)/8$ for $s=k\bmod4$ and $0\le s(4-s)/8\le1/2$. The balanced 4-partite graph has no $K_5$, hence no $K_6-e$, which contains a $K_5$. $\square$

The two lemmas give Theorem 1 generically and then without genericity by perturbation. For $m=6$ it gives $2\binom62+2t_4(6)=56$.

## 4. Twelve vertices: attainability and verification

Use the twelve points $\pm p_i$, where the six positive representatives, in the certificate's order, are

```text
(17, 0, 0, 0), (0, 17, 0, 0), (0, 0, 17, 0), (0, 0, 0, 17),
(-6, 9, -12, 19), (-10, -19, 14, -8).
```

The first four representatives span. Exact arithmetic verified that all twelve are vertices and that the polytope has 56 edges. The two independent edge tests (enumerating supporting facets and solving strict feasibility on the polar two-plane) give identical labelled edge sets. A compact third check merely evaluates strict rational supporting functionals for 28 distinct antipodal edge orbits, proves the lower bound without an exhaustive enumeration, and together with Theorem 1 proves exactness. See [REPORT.md](REPORT.md) for replay and provenance. No Lean proof or human/expert review yet.

## 5. Scope and comparison

On the scale $n^2/2$ the verified literature baseline is $3/4$ below and $15/16$ above, and Theorem 1 replaces $15/16$ by $7/8$. The coefficient gap drops from $3/16$ to $1/8$, a reduction by one third. The new upper bound is not asserted sharp for larger $n$; $F(12)=56$ is just the first size beyond classical full 2-neighborliness at $n=10$. The novelty check is documented separately; no priority guarantee and no claim that prior central Gale arguments are themselves new.
