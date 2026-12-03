# A counterexample to recovering global invariant distributions from the augmented fibers

## Source and exact scope

The [2016 MathOverflow problem](https://mathoverflow.net/questions/247345) asks whether a fiberwise equality of invariant distribution spaces implies the corresponding global equality. The setting is a continuous action of a locally compact totally disconnected Hausdorff group $G$ on a locally compact totally disconnected Hausdorff space $X$, a closed invariant subset $Z$, and a continuous map $q:X\setminus Z\to Y$ into another such space. For each $y\in Y$ set $X_y=Z\cup q^{-1}(\{y\})$. The assumptions require that each $X_y$ be invariant and that $Z$ be closed in each $X_y$. A test function is in the complex linear span of compact open indicators. A distribution is a complex linear functional on these test functions. Pushforward from $Z$ evaluates such a functional on the restriction of the test function to $Z$.

**Counterexample.** There are $G,X,Y,Z,q$ as above for which every invariant distribution on $X_y$ comes from an invariant distribution on $Z$, for every $y$, but some invariant distribution on $X$ does not come from $Z$.

## Proof

Take $X=\mathbb Z\cup\{-\infty,+\infty\}$ with the order topology, $G=Y=\mathbb Z$ discrete, and $Z=\{-\infty,+\infty\}$. The action of $m\in G$ sends $j$ to $j+2m$ and fixes the endpoints. On $X\setminus Z$ let $q(j)$ be the remainder of $j$ modulo $2$, in $\{0,1\}\subset Y$. The order topology is Hausdorff, and an open cover has a finite subcover by first covering the two tails and then the remaining finite set. Singletons of integers and the corresponding left and right rays give a basis of open and closed sets, so $X$ is totally disconnected. Each translation preserves the order and is a homeomorphism. The action is continuous since $G$ is discrete, and $q$ is continuous on its discrete domain. Each augmented fiber is closed because its complement is a union of isolated singletons. It is invariant and contains the closed set $Z$.

A test function on $X$ or an augmented fiber is locally constant, since a compact open subset of a Hausdorff space is closed as well. In particular, it is constant on a tail at each endpoint. Restrictions of compact open indicators to these closed subspaces are again compact open indicators. Hence endpoint evaluations are well defined and invariant.

For $y=0$ or $1$, suppose $D_y$ is invariant on $X_y$. For any integer $j\in X_y$, let $f$ be the indicator of the ray $x>j+1$ inside $X_y$. Then $f(x+2)-f(x)$ is the indicator of $\{j\}$, since $j$ is the only integer of that parity with $x\le j+1<x+2$. Both endpoints are fixed by translation. The ray is compact and open inside $X_y$. Invariance therefore forces $D_y(1_{\{j\}})=0$. From an arbitrary test function subtract a linear combination of the constant function and a ray indicator chosen so that the difference vanishes at both endpoints. That difference is supported on finitely many integers, and $D_y$ vanishes on it. It follows that $D_y$ is a linear combination of the endpoint evaluations. If $y$ is neither $0$ nor $1$, $X_y=Z$, so the same equality of spaces holds directly.

On the whole of $X$, put
$$
D(f)=\sum_{m\in\mathbb Z}\bigl(f(2m)-f(2m+1)\bigr).
$$
Both terms of a summand are equal on each sufficiently far tail, so only finitely many differences are nonzero. This formula is linear. Translating $f$ by $2j$ reindexes the sum through $m\mapsto m+j$, so $D$ is invariant. On the singleton indicator $1_{\{0\}}$ it has value one, whereas every distribution pushed forward from $Z$ has value zero there. This disproves the global equality.

## Lean statements

OMA.S_mo_247345.main states the proposed implication from equality on the augmented fibers to equality on the whole space. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-247345/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-247345/proof.lean)
