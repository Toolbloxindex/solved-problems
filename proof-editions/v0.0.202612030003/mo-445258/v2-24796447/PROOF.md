# A counterexample to stabilization of the dimension-one kernel at its second iteration

## Source and exact scope

[D. S. Lipham's MathOverflow problem (2023)](https://mathoverflow.net/questions/445258) asks whether the third and second dimensional kernels agree for every separable metric space of small inductive dimension $n$, with $n$ fixed throughout the iteration. At a point of a subspace, local dimension is at most $k$ if arbitrarily small open neighborhoods in that subspace have frontier of small inductive dimension strictly less than $k$. Local dimension exactly $n$ means that the bound holds for $n$ and fails for every natural $k<n$. The empty frontier has dimension $-1$. Write $\Lambda_n(Y)$ for the points of $Y$ with local dimension exactly $n$ measured in $Y$.

**Counterexample.** There is a separable metric space $X$ of small inductive dimension $1$ with $\Lambda_1^2(X)\ne\varnothing$ and $\Lambda_1^3(X)=\varnothing$. In particular the proposed equality for all $n$ and $X$ fails.

## Proof

### A subspace with two kinds of points

Let $P=\{0,1,2\}^{\mathbb N}$ have the product topology of discrete factors. For a code $b\in P$, start with $I_0(b)=[0,1]$. At stage $j$, the digit $b_j$ leaves $I_j(b)$ unchanged if zero, takes its closed left half if one, and takes its closed right half if two. Write $I(b)=\bigcap_j I_j(b)$ and let
$$
K=\{(b,t): b\in P,\ t\in I(b)\}.
$$
This is compact because each interval condition is closed and depends on a finite prefix, and $P\times[0,1]$ is compact. Call a code finite if eventually zero. For a finite code $b$, $I(b)$ is a nondegenerate interval with rational endpoints. Otherwise infinitely many halvings make $I(b)$ a singleton. Let $N$ be the points of $K$ with finite code and rational height $t$, and $E$ the points of $K$ with nonfinite code. Put $W=N\cup E$. The set $N$ is countable and nonempty. Every point in $N$ has another point of $N$ with the same code, since its height lies in a nondegenerate interval with rational endpoints.

The set $E$ is dense in $K$. For every fixed $j$, the condition that some digit from $j$ onwards be nonzero is open and dense in $K$. At a point failing that condition, one may introduce a single nonzero digit arbitrarily far out, choosing a half that contains the given height. The changed code tends to the original code. Baire's theorem for the compact metric space $K$ gives density of the intersection of these open dense sets, which is $E$. In particular $W$ is dense in $K$, and we may choose a countable $B\subseteq E$ dense in $W$ by second countability.

Every point of $E$ has a basis of clopen neighborhoods in $W$. If a relative open neighborhood of $(b,t)$ comes from an ambient open set $U$, the projection of $K\setminus U$ onto $P$ is compact and omits $b$, since over $b$ the fiber in $K$ is a singleton. A clopen cylinder about $b$ avoiding that projection pulls back to the required clopen neighborhood.

A clopen subset $U$ of $W$ cannot split two points of $N$ with the same code. For suppose it does, and let $S$ be the set of finite codes split in this way. For each $b\in S$, the midpoint of $I(b)$ gives a rational height in the fiber. Its membership in $U$ determines one of the two original points with the opposite membership. The midpoint and that point lie in a common closed half of $I(b)$. Add the corresponding nonzero digit arbitrarily late in the code and keep the two heights fixed. The resulting points converge to the selected points, so for all sufficiently late changes they stay on opposite sides of $U$. The changed codes are distinct from $b$ and lie in $S$. Thus $\overline S$ has no isolated points.

Let $A_0,A_1$ be the closures in $K$ of $U$ and $W\setminus U$. They cover $K$ by density, and their intersection misses $W$ because $U$ is clopen there. If a fiber interval over $b\in S$ meets both parts of the split, connectedness of this whole interval in $K$ forces it to meet $A_0\cap A_1$. Therefore $S$ lies in the projection of $A_0\cap A_1$, a compact set of finite codes because all points over nonfinite codes belong to $W$. This projection also contains $\overline S$. A nonempty countable compact metric space cannot have no isolated points, by Baire's theorem applied to the complements of its singletons. This is a contradiction.

### The ambient space and its dimension

Take $X=(W\times N)\cup(B\times E)$ with the subspace topology of $(P\times\mathbb R)^2$. It is metrizable and second-countable, hence separable. It has a basis of boxes obtained by restricting each code to a clopen cylinder and each height to an open interval. Choose the first interval's endpoints outside the countable set of heights of $B$, and the second interval's endpoints irrational. Such choices are possible inside any prescribed neighborhood.

The frontier of each box is contained in the union of the first-height and second-height faces. The first-height part must have second point in $N$ because the first height excludes $B$. The second-height part must have first point in $B$ because an irrational second height excludes $N$. The two parts are closed in the frontier and disjoint, hence clopen there. The first embeds in a product of $P$, a finite set of heights and $N$. The second embeds in a product of $B$, $P$ and a finite set of heights. Each factor has a clopen basis: for $P$ use cylinders, and in a countable metric space use balls whose radii avoid the countable set of distances from the center. Products and subspaces inherit a clopen basis, so both faces and the frontier have small inductive dimension below one. This proves $\operatorname{ind}X\le1$ and gives the same upper bound for its subspaces by monotonicity of small inductive dimension in metric spaces.

### The three iterations

A point in $B\times E$ has a clopen neighborhood basis in $X$, by the clopen bases of its two coordinates in $W$. If $(w,p)\in W\times N$ had such a basis in $X$, choose $q\in N$ with the same code as $p$ and a different height. There would be a clopen set containing $(w,p)$ and omitting $(w,q)$. By continuity of the two sections $z\mapsto(z,p)$ and $z\mapsto(z,q)$, the same separation holds for $z$ in a neighborhood of $w$ in $W$. Pick $z$ in that neighborhood from the dense set $B$. Over $z$ the entire fiber $\{z\}\times W$ lies in $X$, so restricting the clopen set to it splits the same code, which is impossible. Thus the points of local dimension one are exactly $W\times N$. This also proves $\operatorname{ind}X=1$, since $W\times N$ is nonempty.

Inside $W\times N$, points with first coordinate in $E$ have clopen neighborhood bases by the product argument. If the first coordinate is in $N$, a clopen neighborhood basis would separate it from a second point with the same finite code along a copy of $W$ with the second coordinate held fixed. Again this is impossible. Therefore $\Lambda_1^2(X)=N\times N$. This is nonempty and countable, so has a clopen basis everywhere. It follows that $\Lambda_1^3(X)=\varnothing$.

## Lean statements

`OMA.S_mo_445258.main` states stabilization at the second iteration. `Mo445258.no_node_split` proves the clopen separation obstruction and `Mo445258.frontier_box` gives the dimension bound. `Mo445258.noStabilizationAtOne` computes the three layers and supplies the contradiction used by `OMA.disproof`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-445258/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-445258/proof.lean)
