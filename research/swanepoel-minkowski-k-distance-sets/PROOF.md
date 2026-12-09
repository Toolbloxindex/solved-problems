# An upper bound of 37 for two-distance sets in three-dimensional normed spaces

## Introduction

A finite set is a two-distance set if its nonzero pairwise distances take at most two values. In 1999, Konrad J. Swanepoel conjectured that a set with at most $k$ nonzero pairwise distances in a $d$-dimensional real normed space has at most $(k+1)^d$ points, with the maximum attainable exactly for parallelotope unit balls. He proved the conjecture for normed planes and for parallelotope norms, while Petty's equilateral theorem gives the case of one distance. The first unrestricted case asks for the bound 27 in dimension three with two distances. [Swanepoel, Conjecture 1 and Theorems 1 and 3](https://arxiv.org/pdf/0712.0953v1#page=2), [Petty, Theorem 4](https://doi.org/10.1090/S0002-9939-1971-0275294-8).

Swanepoel's Theorem 5 gives 64 in this case. His proof of Lemma 3 gives at most 27 for a distance ratio of at most two and splits a set at larger ratios into equilateral classes. In a non-parallelotope norm, Petty's theorem gives at most seven points in each class and at most seven classes by taking one representative from each class. Thus the two results together give at most 49 points. [Swanepoel, Theorem 5 and proof of Lemma 3](https://arxiv.org/pdf/0712.0953v1#page=3), [Petty, Theorem 4](https://doi.org/10.1090/S0002-9939-1971-0275294-8).

**Theorem 1.** A finite set in a three-dimensional real normed space with at most two distinct nonzero pairwise distances has at most 37 points.

Corollary 3 gives the sharp bound 27 when the two distances have ratio at most three. Equality forces a parallelotope unit ball and a ratio of two. Proposition 4 gives the cardinality and equality conclusions for polytopal unit balls with at most four pairs of facets, at every ratio. The unrestricted 27-point bound and equality question remain open.

The short-ratio packing and the decomposition into classes are due to Swanepoel. Our contribution is to expand each class about a point in its convex hull while preserving the separation between classes. A volume estimate then depends on the radii of the original classes. Radon's and Helly's theorems give the required radius bound for large equilateral classes. For seven classes, a normal form for a transversal fixes two or three coordinates throughout six of the classes when the ratio exceeds three. [Schürmann and Swanepoel, Theorem 2.4](https://msp.org/pjm/2006/228-2/pjm-v228-n2-p08-p.pdf#page=6).

## 2. Packing after expansion

Let $B$ be the unit ball and write $\operatorname{vol}$ for three-dimensional Lebesgue measure. For any compact set $U$ of norm diameter at most $D$, the Brunn–Minkowski inequality and $U-U\subseteq DB$ give

$$8\operatorname{vol}(U)\leq \operatorname{vol}(U-U)\leq D^3\operatorname{vol}(B).$$

Thus an $n$-point set of minimum separation $a>0$ and diameter $b$ satisfies $n\leq(1+b/a)^3$. Apply the displayed inequality to the union of the translates of $(a/2)B$ at its points. Their interiors are disjoint, and the union has diameter at most $b+a$. This is the volume estimate in Swanepoel's proof of Lemma 3. [Swanepoel, proof of Lemma 3](https://arxiv.org/pdf/0712.0953v1#page=3).

For exactly two distances, normalize the smaller one to 1 and denote the larger one by $r$. If $r>2$, being equal or at distance 1 is an equivalence relation by the triangle inequality. Let $A_1,\ldots,A_q$ be the classes, with $m_i=|A_i|$. Pairs from different classes are all at distance $r$.

Choose $c_i\in\operatorname{conv}(A_i)$ so that $\|x-c_i\|\leq R_i$ for all $x\in A_i$. For $1\leq t_i\leq r$, replace every $x\in A_i$ by $x'=x+(t_i-1)(x-c_i)$. Distinct points in the same class now have distance $t_i$. For $x\in A_i$ and $y\in A_j$ with $i\ne j$, choose a dual unit functional $f$ such that $f(x-y)=r$. Since $c_i$ is a convex combination of points of $A_i$, $f(c_i-y)\leq r$, and similarly $f(x-c_j)\leq r$. Consequently $f(x-c_i)\geq0$ and $f(c_j-y)\geq0$. It follows that

$$f(x'-y')=r+(t_i-1)f(x-c_i)+(t_j-1)f(c_j-y)\geq r.$$

Take the union of the balls with centers $x'$ and radii $t_i/2$ for $x\in A_i$. The interiors are disjoint both within and between classes. If $(t_i-1)R_i+t_i/2\leq Q$ for all $i$, every point of the ball at $x'$ is within $Q$ of $x$. The union therefore has diameter at most $r+2Q$. Applying the volume estimate to the union proves

$$\sum_i m_i\left(\frac{t_i}{r}\right)^3\leq\left(1+\frac{2Q}{r}\right)^3.\tag{1}$$

## 3. Centers of equilateral sets

**Lemma 2.** A nonempty finite set of diameter at most 1 in a three-dimensional normed space has a point in its convex hull at distance at most $3/4$ from every point of the set. A set of at most three points, or an equilateral set of at least five points and diameter 1, admits such a center at radius $2/3$.

For the first assertion apply Helly's theorem in dimension three to the balls of radius $3/4$ centered at the given points and to the convex hull itself. Any subfamily of at most four intersects, as the average of the centers of its balls is in the convex hull and within $3/4$ of those centers. A subfamily without balls intersects in the convex hull. The average also proves the radius $2/3$ assertion for at most three points.

Now consider five points at pairwise distance 1. For a pair $u,v$, a dual unit functional with $f(u-v)=1$ takes its maximum and minimum over the set at $u$ and $v$, respectively. In particular every point is a vertex of the convex hull. Indeed, if a point is a convex combination of other points and one point of that combination is $v$, the functional for that pair gives a contradiction.

Radon's theorem in dimension three gives two disjoint convex combinations of the five points with a common value. Each uses at least two points because all five are vertices. If the combination uses only four points, add the unused point to one side with coefficient zero. Write the resulting equality as

$$p=\mu_1 a_1+\mu_2 a_2=\sum_{j=1}^3\lambda_j b_j,$$

with both coefficient lists summing to one. For each pair $a_i,b_j$, normalize the norming functional by adding a constant so that its values there are 1 and 0, respectively. All its values on the five points are between 0 and 1. Evaluating it on $p$ gives $\mu_i\leq 1-\lambda_j$. Thus $\lambda_j\leq\mu_*:=\min(\mu_1,\mu_2)$ for every $j$ and $1/3\leq\mu_*\leq1/2$.

Put $t=1/(3\mu_*)$ and define

$$c=tp+\sum_{j=1}^3(1/3-t\lambda_j)b_j.$$

The coefficients outside $tp$ are nonnegative and sum to $1-t$. Substitution of the expansion of $p$ in the $b_j$ gives a convex combination with coefficient $1/3$ on each $b_j$. Substitution of the expansion in the $a_i$ gives coefficients $t\mu_i\geq1/3$ on each $a_i$. A point having coefficient at least $1/3$ in a convex combination of points of diameter 1 is within $2/3$ of the combination. This proves the five-point case.

For a larger equilateral set, each subfamily of at most four balls of radius $2/3$ can be tested using a five-point subset containing their centers. The resulting point is also in the convex hull of the whole set. Helly's theorem gives the desired center. $\square$

## 4. Proof of Theorem 1

Petty's theorem gives at most eight points if the set is equilateral, and Swanepoel's Theorem 1 gives at most 27 if the unit ball is a parallelotope. Sets of size at most one also satisfy the claim. Assume henceforth that the norm has a non-parallelotope unit ball and that exactly two distances occur. If $r\leq2$, the packing estimate gives at most $(1+r)^3\leq27$. For $r>2$, both the number of classes and the size of each class are at most seven. To bound the number of classes, take one point from each and apply Petty's theorem, including its equality characterization. [Petty, Theorem 4](https://doi.org/10.1090/S0002-9939-1971-0275294-8), [Swanepoel, Theorem 1](https://arxiv.org/pdf/0712.0953#page=1).

If $2<r\leq3$, take all $t_i=r$ and use $R_i=3/4$. In (1) we may take $Q=(3/4)(r-1)+r/2$, obtaining

$$|S|\leq\left(\frac72-\frac{3}{2r}\right)^3\leq27.$$

### Seven classes with $r>3$

Normalize the long distance to 1, so that each class has diameter at most $1/r$. By Theorem 2.4 of Schürmann and Swanepoel, after a linear change of coordinates and a translation the seven representatives can be taken to be

$$ (0,0,\lambda),\ (0,1,0),\ (0,1,1),\ (1,0,0),\ (1,0,1),\ (1,1,0),\ (1,1,1) $$

for $0\leq\lambda\leq1$, with $P_\lambda\subseteq B\subseteq[-1,1]^3$, where $P_\lambda$ is the convex hull of their pairwise differences. The cited form gives a homothet of the listed set. The vectors $(1,0,1)$ and $(1,0,-1)$ are in the cited polytope, so their midpoint is in the transformed ball. Because the ball lies in the cube, this midpoint has norm one. The representatives are also at distance one, so the homothety has absolute scale one. Central symmetry allows us to take a positive scale. [Schürmann and Swanepoel, Theorem 2.4 and its proof in §6](https://msp.org/pjm/2006/228-2/pjm-v228-n2-p08-p.pdf#page=6).

For every coordinate $j$, the face section of $P_\lambda$ at $z_j=1$ contains the diamond $\sum_{h\ne j}|z_h|\leq1$. For $j=1$, the diamond's four vertices are $(1,0,\pm1)$, $(1,-1,0)$ and $(1,1,0)$. The first two and $(1,-1,0)$ are differences of representatives. The last lies between $(1,1,-\lambda)$ and $(1,1,1-\lambda)$, which are also differences. The second coordinate follows by swapping the first two. For $j=3$, the four vertices $(\pm1,0,1)$ and $(0,\pm1,1)$ are differences. The negative sections follow by symmetry. Thus whenever a vector $z$ has $\sum_{h\ne j}|z_h|\leq|z_j|$ with $z_j\ne0$, its norm is $|z_j|$. The lower bound follows from $B\subseteq[-1,1]^3$ and the upper bound follows from the diamond.

If two representatives $p,w$ differ by a coordinate unit vector in coordinate $j$, take any $u$ in the class of $p$. Each coordinate of $u-p$ has absolute value at most $1/r$. The $j$-coordinate of $u-w$ has absolute value at least $1-1/r>2/r$, while the sum of the absolute values in the other coordinates is at most $2/r$. Thus $\|u-w\|=|u_j-w_j|$. Since this distance is 1 and the sign of $u_j-w_j$ is fixed, $u_j=p_j$. The representatives $(0,1,0),(0,1,1),(1,0,0),(1,0,1)$ each have such neighbors in two coordinate directions in the displayed set. Their classes lie on lines and have at most two points apiece. The representatives $(1,1,0)$ and $(1,1,1)$ each have such neighbors in three directions, so their classes are singletons. The class of $(0,0,\lambda)$ has at most seven points. The resulting bound is $4\cdot2+2+7=17$.

### At most six classes

Return to the normalization with distances 1 and $r$. If at least two classes have size four, then $|S|\leq2\cdot4+4\cdot7=36$. Otherwise use $R_i=2/3$ for classes of sizes other than four, as allowed by Lemma 2, and take $t_i=r$ on those classes. For the possible class of size four use $R_i=3/4$ and $t_i=1+(14/15)(r-1)$. Both choices give $(t_i-1)R_i+t_i/2=Q$ with $Q=1/2+(7/6)(r-1)$ using the stated upper bounds $R_i$. Thus (1) yields

$$|S|\leq\left(\frac{10}{3}-\frac{4}{3r}\right)^3
      +4\left(1-\left(\frac{14}{15}\right)^3\right)
      <\frac{127524}{3375}<38.$$

Here the second summand bounds the loss in the weight of the possible four-point class since $t_i/r>14/15$. Integrality gives $|S|\leq37$. $\square$

## 5. Equality at bounded ratios and norms with few facets

**Corollary 3.** In dimension three, a two-distance set whose larger distance is at most three times its smaller distance has at most 27 points. If it has 27 points, the unit ball is a parallelotope and the distance ratio is two. Every parallelotope norm attains equality at ratio two.

For $r\leq2$ use the packing of balls of radius $1/2$ at the original points, and for $2<r\leq3$ use the packing of balls of radius $r/2$ after uniform expansion. The displayed cardinality estimates can be equalities at 27 only for $r=2$ and $r=3$, respectively. In either equality case the union $U$ is a packing of equal balls with $8\operatorname{vol}(U)=D^3\operatorname{vol}(B)$, where $D$ is the upper bound on the diameter used in the proof. If $K=\operatorname{conv}(U)$, then $K-K\subseteq DB$, so

$$8\operatorname{vol}(U)\leq8\operatorname{vol}(K)\leq\operatorname{vol}(K-K)\leq D^3\operatorname{vol}(B).$$

Thus $U=K$, since $U$ is closed and $K$ is full-dimensional. Equality in Brunn–Minkowski for $K$ and $-K$ makes $K$ centrally symmetric up to translation, and equality of volumes gives $K-K=DB$. Hence $K$ is a translate of $(D/2)B$. In both cases each packed ball has radius $D/6$, so $K$ is tiled by 27 translates of a positive homothet of $K$ with factor $1/3$. Groemer's finite tiling theorem forces $K$ and $B$ to be parallelotopes. The binary encoding below excludes 27 at $r=3$ in a parallelotope norm. The three-by-three-by-three grid in the maximum norm attains 27 at $r=2$. [Groemer, Hilfssatz 2](https://link.springer.com/article/10.1007/BF01322659), [Draisma, McAllister and Nill, Theorem 3.2](https://pure.tue.nl/ws/files/3382205/615903033247057.pdf#page=4), [Swanepoel, Theorem 1](https://arxiv.org/pdf/0712.0953#page=1).

**Proposition 4.** In a norm of the form $\|x\|=\max_{1\leq j\leq m}|f_j(x)|$, with real linear functionals $f_j$, a two-distance set at ratio greater than two has at most $2^m$ points. Consequently Swanepoel's cardinality and equality conclusions for $d=3$, $k=2$ hold for norms whose polytopal unit ball has at most four pairs of facets.

Normalize the distances to 1 and $r>2$, and form the same classes as above. For each class and coordinate $f_j$, assign bit 0 to its minimum and bit 1 to its maximum if they differ. Assign arbitrary bits at other values. If the coordinate is constant on the class, assign 0 when it equals the global minimum and 1 when it equals the global maximum. These requirements conflict only when the coordinate is globally constant, in which case assign 0 everywhere for that coordinate.

For a pair in the same class, some coordinate difference is 1, so that pair realizes the two different extrema of its class in that coordinate. For a pair in different classes, some coordinate difference is $r$, so the pair realizes the two global extrema in that coordinate. A global extremum is also a class extremum, and the rule for the constant case uses the same bit. All pairs are therefore separated by their bit vectors. For $m=3$ this gives eight at $r>2$, including the parallelotope case of Corollary 3. For $m\leq4$ it gives at most 16 at $r>2$. At ratios at most two, Corollary 3 gives the cardinality and equality conclusions. $\square$

## Verification

The new bounds and equality implications are analytic. Gemini 4 Neon independently reviewed the argument and reports separate exact rational spot checks of the center construction, the face diamonds and the binary encoding. The written proof has independent AI review. Human specialist review and Lean formalization remain pending.

The companion Python 3.14.4 lattice scan is supplementary. The original runs used an Intel Core i5-10400 and took about 51 CPU seconds. The JSON Lines logs identify the norms, graph hashes and witnesses. The verifier rebuilds 8,481 graphs across 42 boxes, checks all reported witnesses and independently solves 173 small clique instances. The independent reviewer also reports a separate check of all 629 graphs in the two smallest box sizes. The separate review code is unavailable in the supplement.

Run the following commands in the extracted replay archive. Its DOI and SHA-256 are given above.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify.py data/scan.jsonl data/scan-large.jsonl
```

AI use. OpenAI Codex (GPT-6 family) developed and prepared the proof, scan and exposition. Gemini 4 Neon independently reviewed the proof. The author takes responsibility for the content as published.
