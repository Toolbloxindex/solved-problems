# Balance above 1/3 for finite cover trees with exactly the mixed three-pair split–join incidence

## Result

Let $P$ be a finite poset whose undirected cover graph is a tree, with covers directed upward. A split has at least two upper covers and a join has at least two lower covers. Suppose the complete set of ordered pairs of a split strictly below a join is
$$
\{(s,t),(s,v),(u,t)\},\qquad s\parallel u,\qquad t\parallel v.
$$
Write $p(x,y)=\Pr(x\prec y)$ in a uniform random linear extension and $\delta(P)=\max_{x\ne y}\min(p(x,y),p(y,x))$.

**Theorem.** Every such $P$ satisfies $\delta(P)>1/3$. The $1/3$ equality locus in this family is empty.

## Source and scope

This is the mixed-incidence restriction of Anish Gupta’s Question 17. Gupta’s Proposition 3 and Corollary 6, revised 30 July 2026, already imply strictness for this incidence through order 14. Every tree in the family contains an induced width-three, six-vertex fence, which excludes Gupta’s equality types. Zaguia’s forest theorem gives the closed-interval bound. Other three-pair incidences, arbitrary cover-forest equality and the question for all finite posets remain open here.

The Tomás Correia project’s Stage 5 lemmas and Stage 6 path reduction, both dated 5 December 2026, are cited dependencies. Stage 7 excludes both remaining length patterns, including the four-point attachments.

## Proof

### 1. Necessary comparisons on the short paths

Assume $\delta(P)\le1/3$. Let $k,\ell,r$ be the edge lengths of $s\to t$, $s\to v$, $u\to t$. The campaign's reviewed Stage 6 theorem and its graft restrictions reduce the possible $(k,\ell,r)$, up to duality, to $(1,1,2)$ and $(1,2,2)$. There are neither additional outgoing branches at $s$ nor additional incoming branches at $t$. Write $A,B,L$ for the autonomous inward grafts at $s,u,v$, and $D,E,F$ for the autonomous outward grafts at $t,v,u$. Set
$$
a=|A|,\quad b=|B|,\quad l=|L|,\quad d=|D|,\quad e=|E|,\quad f=|F|.
$$
For $\ell=1$, $a=0$ and $l=1$. For $\ell=2$, $a\ge1$ and $L$ is a singleton or $T\oplus C_1$, where $T=C_2\sqcup C_1$. Thus $l\in\{1,4\}$. The dual restrictions hold at the other end, where $r=2$, $d\ge1$, and $f\in\{1,4\}$. The four grafts $A,B,D,E$ contribute to every comparison of the other labels only through their sizes. At fixed attachment coordinate, their order volumes are respectively constant multiples of $S^a,J^b,(1-H)^d,(1-V)^e$. The constants from the internal orders cancel. Here $S,H,V,J$ denote the coordinates of $s,t,v,u$ in the uniform order polytope. Ordering the coordinates gives a uniform extension because every extension chamber has the same volume. [Stage 6, §§1–3](https://doi.org/10.5281/zenodo.24867148) · [Independent review](https://github.com/Toolbloxindex/solved-problems/blob/fb569aa0f7f3747f26e09af1816477a2165d8da5/research/mixed-split-join-cover-tree-strict-balance/REDTEAM-6.md)

We use the campaign's two-rank slot exchange in the dual. With strict downsets denoted by $D_{<}$ and strict upsets by $U_{>}$, the exchange applies to incomparable $y,c$ with $D_{<}(y)\subseteq D_{<}(c)$ when the private list starting at $c$ and continuing through $U_{>}(c)\setminus U_{>}(y)$ is an ordinary chain, or has at least two ordinary ranks before an autonomous terminal $T$. When $y$ has a private successor relative to $c$, the first swap is strict and $\delta(P)\le1/3$ forces $p(y,c)\ge2/3$. [Stage 5, §1](https://doi.org/10.5281/zenodo.24866951) · [Zaguia, §2](https://arxiv.org/abs/1610.00809v3)

Put $Q=S/V$ and $q=\mathbb E[Q]$. The following three conditions use original, upward probabilities.

- For $\ell=1$, the singleton $w$ in $L$ satisfies $p(w,s)=1/3$ by Stage 6 §2. Given $V$, the coordinate of $w$ is uniform on $(0,V)$ independently of the rest, so $q=1/3$.
- For $\ell=2$ and $l=1$, let $x$ be the interior path vertex and $w$ the singleton. Stage 6 §3 gives $p(x,w)=1/3$. Given $S,V$, the coordinates of $x,w$ are independent uniforms on $(S,V),(0,V)$, respectively. Then $p(x,w)=(1-q)/2$, yielding $p(w,s)=q=1/3$.
- For $\ell=2$ and $l=4$, let $x$ be the interior vertex, $z$ the top of $L$, and $z'$ the upper vertex of the two-chain inside $T$. The dual list beginning at $x$ continues through $s$ and $A$ and has at least two ordinary ranks before any terminal $T$. The dual downsets of $x,z$ coincide and $z$ has private dual successors. This forces $p(x,z)\ge2/3$. In the dual, the downset of $x$ is contained in the downset of $z'$. The private dual list from $z'$ consists of $z'$ and the lower label of its original two-chain. The vertex $x$ has the private dual successor $s$. This gives $p(z',x)\ge2/3$.

There are dual copies of all applicable conditions with $(s,t,v,u)$ replaced by $(t,s,u,v)$ and the order reversed. In particular the left ratio $S/V$ becomes $(1-H)/(1-J)$ on the right.

### 2. Bounding the grafts on the central edge

For $l=4$ and $W=X/V$, where $X$ is the coordinate of $x$, the conditional fourth moment of $W$ at fixed $S,V$ is $(1+Q+Q^2+Q^3+Q^4)/5$. Indeed $X$ is uniform on $(S,V)$. The coordinate of $z$ is the maximum of four independent uniforms on $(0,V)$, and is conditionally independent of $X$. This follows by sampling the sorted coordinates independently of their internal extension and using that $z$ is always last. Therefore $p(x,z)=1-\mathbb E[W^4]\ge2/3$ implies
$$
q+q^2+q^3+q^4\le\mathbb E[Q+Q^2+Q^3+Q^4]\le 2/3.
$$
The polynomial at $5/12$ exceeds $2/3$. This and the singleton cases give $q<5/12$ for both orientations. Because $S<S/V$ and $1-H<(1-H)/(1-J)$ almost surely, $\mathbb E[S]<5/12$ and $\mathbb E[H]>7/12$.

Conditional on $H,V$, the density of $S$ is proportional to $S^a(V-S)^{\ell-1}$ on $(0,M)$, where $M=\min(H,V)$. This follows by integrating the $\ell-1$ internal arm coordinates and the graft at $s$, with the other factors fixed. Its mean is at least $cM$, where
$$c=\frac{a+1}{a+\ell+1}.$$
In fact the mean under the density proportional to $S^a(M-S)^{\ell-1}$ is $cM$, and the density ratio $((V-S)/(M-S))^{\ell-1}$ is nondecreasing. Tilting by a nondecreasing weight raises the mean by the covariance identity with two independent copies. Hence
$$
q\ge c\,\mathbb E[\min(H,V)/V]\ge c\,\mathbb E[H].
$$
When $\ell=2$ and $a\ge4$, $c\ge5/7$, so the right side is strictly greater than $5/12$. Therefore $a\le3$, and likewise $d\le3$.

### 3. Bounding the outer grafts

Let $m=l+a+\ell+1$. The density of $H$ given $S,V$ is proportional to $(1-H)^d g(H)$ on $(S,1)$, where
$$
g(H)=\int_0^H J^b(1-J)^f(H-J)^{r-1}\,dJ.
$$
The factor $(H-J)^{r-1}$ accounts for the interior ranks of the right arm. This integral increases with $H$ because its integrand is nonnegative and increases weakly pointwise on the previous interval. The distribution of $H$ given $S,V$ therefore stochastically dominates the density proportional to $(1-H)^d$ on $(0,1)$, by the increasing likelihood ratio, including zero on the piece removed by truncation. For $0\le y\le1$ it follows that
$$
\Pr(H<yV\mid V)\le 1-(1-yV)^{d+1}\le(d+1)yV.
$$

The marginal density of $V$ is proportional to $V^{m-1}(1-V)^e$ times the function
$$
V\longmapsto
\int_0^1 z^a(1-z)^{\ell-1}
             \left(\int_{Vz}^1 (1-H)^d g(H)\,dH\right)\,dz.
$$
Integrate $S$ after rescaling it to $Vz$ to obtain this expression. The function is nonincreasing. Relative to the beta mean before this tilt,
$$\mathbb E[V]\le m/(m+e+1).$$

When $l=1$, integrate the conditional bound on $\Pr(H<yV\mid V)$ over $y\in(0,1)$ and use §2 to give
$$
\tfrac13=q\ge c\left(1-\tfrac{d+1}{2}\mathbb E[V]\right)
     \ge c\left(1-\frac{(d+1)m}{2(m+e+1)}\right).
$$
Here $c>1/3$. For $l=4$, conditional on $H,V$ with $V\le H$, the density of $(S/V,W)$ is proportional to $(S/V)^a$ for $0<S/V<W<1$. Thus $W$ has density proportional to $W^{a+1}$ and fourth moment $M_4=(a+2)/(a+6)$. On $H<V$, the fourth moment of $W$ is at least $1/5$, because given $S,V,H$, $W$ is uniform on $(Q,1)$ and stochastically dominates a uniform on $(0,1)$. Consequently
$$
\tfrac13\ge \mathbb E[W^4]\ge M_4-(M_4-\tfrac15)\Pr(H<V)
 \ge M_4-(M_4-\tfrac15)\frac{(d+1)m}{m+e+1}.
$$
Since $(M_4-1/3)/(M_4-1/5)=5a/[6(a+1)]$, the two bounds are
$$
0\le e\le
\begin{cases}
\left\lfloor\dfrac{(d+1)mc}{2(c-1/3)}-m-1\right\rfloor,& l=1,\\[6pt]
\left\lfloor\dfrac{6(d+1)m(a+1)}{5a}-m-1\right\rfloor,& l=4 .
\end{cases}
$$
A negative upper bound excludes the parameter choice. The same inequalities with $(\ell,l,a,d,e)$ replaced by $(r,f,d,a,b)$ bound $b$. The cutoffs apply to every feasible orientation of the four size-only grafts.

### 4. Exact residual

Replace $A,B,D,E$ by chains of their respective sizes, which preserves the comparisons used in §1. Cut $s<t$. On the left of the cut, the labels before $v$ form a shuffle of the $a+\ell$-label path through $s$ and the $l$-label inward graft $L$. The local order then ends with $v$ and its outward chain. The right of the cut has the dual description. For every local order record the rank at the edge and the comparisons from §1. For fixed local ranks $i$ for $s$ and $j$ for $t$ in sides of sizes $n_L,n_R$, the number of mergers is
$$
\binom{n_L+n_R}{n_L}
-
\sum_{k=0}^{i-1}\binom{j-1+k}{k}\binom{n_R-j+n_L-k}{n_L-k}.
$$
The subtracted mergers have exactly $k<i$ left labels before $t$. The counting formula and multiplicities give the total and comparison counts in integers.

Use duality to arrange $\ell\le r=2$, and if $\ell=r=2$ to arrange $l\le f$. The cutoffs and local comparisons then give the following exact certificate. “Left passes” means that all necessary comparisons on the left hold. The size is the number of vertices in the tested diagram.

| $(\ell,l,f)$ | Diagrams | Left passes | Both pass | Maximum size |
|---|---:|---:|---:|---:|
| $(1,1,1)$ | 12 | 0 | 0 | 14 |
| $(1,1,4)$ | 226 | 0 | 0 | 32 |
| $(2,1,1)$ | 1,913 | 0 | 0 | 54 |
| $(2,1,4)$ | 5,308 | 0 | 0 | 90 |
| $(2,4,4)$ | 14,763 | 2 | 0 | 126 |

The two diagrams passing the left comparisons have $(a,d,e,b)=(1,3,0,0)$ and $(1,3,0,1)$. On their right arms in the dual orientation, the comparison corresponding to $p(x,z)$ is $399225456/744585912$ and $778887576/1506877128$, respectively. Both lie strictly between $1/3$ and $2/3$. Thus there is no $\delta(P)\le1/3$ configuration under the short-path restrictions. The Stage 6 exclusions handle the other path lengths and grafts, proving the theorem. [Audit code](https://github.com/Toolbloxindex/solved-problems/blob/main/research/complete-mixed-split-join-cover-tree-strict-balance/code/stage7_audit.py) · [Exact transcript](https://github.com/Toolbloxindex/solved-problems/blob/main/research/complete-mixed-split-join-cover-tree-strict-balance/data/stage7-audit.txt)

Verification uses integer rank-shuffle counts, exact order-polytope integration and an independently written chain-prefix ideal traversal. The project’s linear-forest (commit 5c2ed67), [finite-core](https://doi.org/10.5281/zenodo.24866116), single-corridor and [one-pair](https://doi.org/10.5281/zenodo.24866713) results are also dated 5 December 2026.

## Verification

Written proof independently reviewed by AI. Human expert and Lean verification are pending. Exact counts certify the 22,222 finite residual diagrams.

## References

- [Anish Gupta, *Balance Constants, Majority Cycles, and the Gold Partition Conjecture through Fourteen Elements* (30 July 2026), Proposition 3, Corollary 6 and Question 17](https://arxiv.org/abs/2607.23926v2), source and poser. Statement adapted by the Tomás Correia research project.
- [Imed Zaguia, *The 1/3–2/3 Conjecture for Ordered Sets whose Cover Graph is a Forest* (2019), §2 and Theorem 6](https://arxiv.org/abs/1610.00809v3).
- [Tomás Correia, fed-terminal and shared-endpoint theorem (5 December 2026), §1](https://doi.org/10.5281/zenodo.24866951).
- [Tomás Correia, mixed-incidence path reduction (5 December 2026), §§1–3](https://doi.org/10.5281/zenodo.24867148).

## Credits and license

Statement by the Tomás Correia research project. OpenAI Codex (GPT-6) assisted proof development, source checking, code and exposition. A separate GPT-6.2 Sol high session independently reviewed the mathematics and reproduced the finite counts. OpenAI Codex prepared this edition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
