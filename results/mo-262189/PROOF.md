# Closed subgroups of connected real Lie groups have at most countably many components

## Source and exact scope

Mikhail Borovoi asks whether the component group of every closed subgroup of a connected Lie group is finite or countably infinite. [MathOverflow problem 262189](https://mathoverflow.net/questions/262189)

The Lean proof uses the statement credited to @journeyseeker29-dotcom in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

A closed subgroup of a connected finite-dimensional real Lie group can have only finitely or countably infinitely many connected pieces. Connectedness within the subgroup is taken in its inherited topology, and the ambient group needs no separate countability hypothesis. The connected pieces are the cosets of the identity component $H^\circ$, so counting them counts the elements of $\pi_0(H)=H/H^\circ$. This gives a full affirmative answer under the usual finite-dimensional real Lie group convention.

**Theorem.** For every $n\in\mathbb N$, let $G$ be a topologically connected group with a charted space structure modelled on $\mathbb R^n$ and $C^\infty$ multiplication and inversion. For every subgroup $H\le G$ that is closed in $G$, the set of connected components of $H$ in its subspace topology is at most countable.

## Proof

### Multiplication in coordinates

Write $E=\mathbb R^n$ with its Euclidean norm. Translate the chart at the identity by subtracting the coordinate of $1$. This gives a chart $e\colon U\to V$ between open sets, with $1\in U$ and $e(1)=0$. Write $g=e^{-1}$ on $V$. We first find $r>0$ with $\overline B(0,r)\subset V$ such that, whenever $\lVert a\rVert,\lVert b\rVert<r$, the product $g(a)g(b)$ belongs to $U$ and
$$
\lVert e(g(a)g(b))-a-b\rVert\le \frac{\lVert b\rVert}{8}.
\tag{1}
$$

Continuity of $g$ at $0$ and of multiplication at $(1,1)$ ensures that $F(a,b)=e(g(a)g(b))$ is defined near $(0,0)$. Smoothness of multiplication in charts and smoothness of the coordinate translations make $F$ smooth at $(0,0)$. The strict differentiability theorem for smooth maps of real normed spaces gives a derivative $D$ such that, for $p,q$ sufficiently near $(0,0)$,
$$
\lVert F(p)-F(q)-D(p-q)\rVert\le \tfrac18\lVert p-q\rVert.
$$
Since $F(0,b)=b$ near $0$, differentiating the restriction to the second factor gives $D(0,b)=b$. Take $p=(a,b)$ and $q=(a,0)$. Then $F(q)=a$, and in the product maximum norm $\lVert p-q\rVert=\lVert b\rVert$. Taking $r$ small enough for both points to lie in the derivative neighborhood, for all the products to lie in $U$, and for the closed ball to lie in $V$ gives (1).

For any closed $S\subset G$, the set $\overline B(0,r)\cap g^{-1}(S)$ is compact. The ball is compact in finite-dimensional Euclidean space and lies in the domain of the continuous inverse chart, so this set is closed in the ball. We use this first with $S=H$ and write $K=\overline B(0,r)\cap g^{-1}(H)$. It contains $0$ because $g(0)=1$.

### Chains of powers in the chart

In a compact metric space, a limit of endpoints of finite chains from a fixed point belongs to its connected component if the maximum step length tends to zero. To see this, use the compact Hausdorff theorem that a connected component is the intersection of all relatively open and closed sets containing the point. In a compact metric space, each such set and its complement are compact. If the limit were in the complement, these two sets would be nonempty and disjoint, and the distance function on their product would attain a strictly positive minimum. All sufficiently late chains have steps shorter than that minimum, so induction from their starting point keeps every vertex in the open and closed set. Closedness then puts the limit there as well.

Suppose $\lVert b\rVert<r$ and the nonnegative integer $m$ satisfies $m\lVert b\rVert\le r/2$. For $0\le j\le m$, the power $g(b)^j$ lies in $U$, and with $p_j=e(g(b)^j)$ we have
$$
\lVert p_j-jb\rVert\le j\lVert b\rVert/8,
\qquad
\lVert p_j\rVert<r.
$$
Indeed, the identity gives $p_0=0$. Given the bounds at $j<m$, apply (1) with $a=p_j$. The product lies in $U$ and $\lVert p_{j+1}-p_j-b\rVert\le\lVert b\rVert/8$. The triangle inequality adds this error to the previous one. It also gives $\lVert p_{j+1}\rVert\le (9/8)(j+1)\lVert b\rVert\le 9r/16<r$, which allows the induction to continue. Each step has length at most $(9/8)\lVert b\rVert\le 2\lVert b\rVert$.

Now suppose $b_i\to0$, with $b_i\ne0$ and $g(b_i)\in H$ eventually, and suppose $b_i/\lVert b_i\rVert\to v$ for a unit vector $v$. Fix $0<t<r/2$. For sufficiently large $i$ let
$$
m_i=\left\lfloor\frac{t}{\lVert b_i\rVert}\right\rfloor,
\qquad \alpha_i=m_i\lVert b_i\rVert.
$$
Then $0\le t-\alpha_i<\lVert b_i\rVert$. The powers up to $m_i$ give a chain in $K$ starting at $0$, because all the powers belong to $H$ and their coordinates have norm less than $r$. Its maximum step length is at most $2\lVert b_i\rVert$. For the endpoint, the power estimate gives $\lVert p_{m_i}-m_i b_i\rVert\le t/8$, where $p_j=e(g(b_i)^j)$ for this chain. Eventually $\lVert b_i/\lVert b_i\rVert-v\rVert<1/16$ and $\lVert b_i\rVert<t/16$. Thus
$$
\lVert m_i b_i-\alpha_i v\rVert\le t/16,
\qquad
\lVert \alpha_i v-tv\rVert\le t/16.
$$
The endpoints eventually lie in $K\cap\overline B(tv,t/4)$, a compact metric space. They have a subsequence converging to a point $y$ in that intersection. The chain argument applied along this subsequence places $y$ in the connected component of $0$ in $K$.

### The identity component is open

Let $J$ be the image in $G$ of the identity component $H^\circ$ of $H$. The identity component is a subgroup. The set $H^\circ\times H^\circ$ is connected, so its image under multiplication is a connected set containing $1$ and lies in $H^\circ$. The same argument for the image of $H^\circ$ under inversion gives closure under inverses. Conjugation fixes the identity and is a homeomorphism of $H$, so the subgroup is normal. It is closed in $H$, as every connected component is closed, and $H$ is closed in $G$. Thus
$$
L=\overline B(0,r)\cap g^{-1}(J)
$$
is compact and contains $0$. Also, every point $y$ obtained in the preceding chain argument satisfies $g(y)\in J$. The inverse chart maps the component of $0$ in $K$ continuously into $H$, so its image is connected and contains $1$.

Suppose every ball about $0$ contained in $V$ contains a point whose inverse chart image lies in $H$ outside $J$. Choosing such points in balls of radii $\min(r,1/(i+1))$ gives a sequence $x_i\to0$ in $K$ with $g(x_i)\notin J$. For each $i$, compactness and nonemptiness of $L$ give a minimizer $q_i\in L$ of the continuous distance to $x_i$. Since $0\in L$, the minimum is at most $\lVert x_i\rVert$, so $\lVert q_i\rVert\le 2\lVert x_i\rVert$ and $q_i\to0$.

Set $c_i=g(q_i)^{-1}g(x_i)$. Smoothness gives continuity of multiplication and inversion, so $c_i\to1$. Eventually $c_i\in U$ and $b_i=e(c_i)$ is defined with $b_i\to0$. For these indices, $g(b_i)=c_i\in H$ because $J\le H$. Also $b_i\ne0$, since $c_i=1$ would give $g(x_i)=g(q_i)\in J$. The normalized vectors $b_i/\lVert b_i\rVert$ lie on the compact unit sphere, so along a subsequence they converge to a unit vector $v$.

Choose an index $k$ on that subsequence and set $t=\lVert b_k\rVert$ so that
$$
\lVert q_k\rVert<r/4,\qquad
0<t<r/8,\qquad
\left\lVert \frac{b_k}{\lVert b_k\rVert}-v\right\rVert<1/8.
$$
The chain argument for this $t$ gives $y\in K$ with $g(y)\in J$ and $\lVert y-tv\rVert\le t/4$. Consequently $\lVert y\rVert\le 2t$ and $\lVert b_k-tv\rVert\le t/8$. Apply (1) to $q_k,y$ and put $w=e(g(q_k)g(y))$. The product is in $U$ and in $J$, and
$$
\lVert w-q_k-y\rVert\le \lVert y\rVert/8\le t/4.
$$
In particular $\lVert w\rVert\le\lVert q_k\rVert+2t+t/4<r$, so $w\in L$.

Because $g(q_k)g(b_k)=g(x_k)$, applying (1) to $q_k,b_k$ gives $\lVert x_k-q_k-b_k\rVert\le t/8$. Hence $\lVert x_k-q_k\rVert\ge 7t/8$. On the other hand, writing $w-x_k$ as the sum of $w-q_k-y$, $y-tv$, $tv-b_k$, and $-(x_k-q_k-b_k)$ gives
$$
\lVert w-x_k\rVert\le t/4+t/4+t/8+t/8=3t/4.
$$
This contradicts the minimality of $q_k$ in $L$, since $t>0$. Therefore some ball about $0$ has the property that its coordinates belonging to $H$ all represent points in $J$. Shrink the ball to lie in $V$. The inverse image of that ball under the chart, intersected with $H$, is a neighborhood of $1$ in $H$ contained in $H^\circ$. A subgroup containing a neighborhood of the identity is open, since its translates of that neighborhood cover it. Thus $H^\circ$ is open.

### Counting the components

The Euclidean charts make $G$ locally compact. Take a compact neighborhood $C_0$ of $1$ in $G$ and let $C=C_0\cup C_0^{-1}$. Inversion is continuous, so $C$ is compact and symmetric. Each set $C^j$ of products of $j$ elements of $C$ is compact by continuity of multiplication, including $C^0=\{1\}$. Their union over $j\in\mathbb N$ is a subgroup, since products concatenate and inverses reverse the order of factors and preserve $C$. This subgroup contains $C_0$, hence is open. An open subgroup is closed because its other cosets are open. Connectedness of $G$ forces this nonempty open and closed subgroup to be all of $G$. Intersecting the sets $C^j$ with the closed subgroup $H$ gives a countable compact cover of $H$.

Left translation by $x\in H$ is a homeomorphism taking $1$ to $x$, so the component of $x$ is the coset $xH^\circ$. Each such coset is open. The quotient map from $H$ to its space of connected components is continuous and surjective by definition of the quotient topology. The preimage of each singleton is an open component, so the component space is discrete. Each compact set in the cover of $H$ maps to a compact subset of this discrete space, which is finite by the open cover by singletons. These finite images cover the component space, making it at most countable.

## Lean statements

- `OMA.S_mo_262189.main` states countability of the connected components of each closed subgroup of a connected smooth real Lie group modelled on finite-dimensional Euclidean space. `OMA.solution` proves that statement.
- `mo262189_coordinates` gives the centered chart and uniform multiplication estimate. `mo262189_compact_chart_inter` proves compactness of the closed coordinate ball restricted to a closed set.
- `mo262189_chain_limit` puts a limit of endpoints of chains with vanishing step lengths in the starting component. `mo262189_power_chain` bounds the errors and step lengths of the chains of powers. `mo262189_ray` uses these facts to find a point in the component of zero within distance $t/4$ of $tv$.
- `mo262189_open_component` proves that the identity component of the closed subgroup is open. `mo262189_sigmaCompact` shows that a connected locally compact topological group has a countable compact cover.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
