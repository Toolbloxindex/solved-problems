# Counterexample to a weak-star continuous left inverse for a norm- and weak-star continuous linear surjection from the real Banach bidual of $\mathbb R^2$ to that of $\mathbb R$

## Source and exact scope

The MathOverflow problem asks for a weak-star continuous counterpart of a continuous selection result. Its displayed identity is $g\circ T=\mathrm{id}_X$, where $T\colon X\to Y$ is a linear surjection, $X$ and $Y$ are strong biduals of Fréchet spaces, and $T$ is continuous for both the strong and the weak-star topologies. The catalogue credits T. Milva for the problem. [MathOverflow problem](https://mathoverflow.net/questions/373265)

The formal assertion is the statement from LeftToSolve's open-math-agents repository (commit 7fb542724604139307b4f3306ddd2ad5cde9de5c). For a real Banach space $E$, write $E^*$ for its continuous dual and $E^{**}$ for the continuous dual of $E^*$ with its norm topology. The strong topology on each of these duals is its norm topology. The weak-star topology on $E^{**}$ is the topology of pointwise convergence on $E^*$.

A linear surjection from the bidual of the real plane to that of the real line can be continuous in both the norm and weak-star topologies while sending distinct inputs to the same output. A map applied to that output cannot recover both inputs. The two spaces are Fréchet spaces, so this refutes the assertion with the composition order displayed in the problem. The fiber-selection motivation concerns a separate right-inverse question, in which $g$ must satisfy $T(g(y))=y$ for each $y$ in the codomain. The supplied thread is incomplete and contains no answers or comments.

**Counterexample.** Let $E=\mathbb R^2$ with the maximum norm and $F=\mathbb R$ with the absolute value norm. The bidual map $T\colon E^{**}\to F^{**}$ of the first-coordinate projection is a norm-continuous linear surjection that is continuous from $\sigma(E^{**},E^*)$ to $\sigma(F^{**},F^*)$. There is no weak-star continuous map $g\colon F^{**}\to E^{**}$ satisfying $g(Tx)=x$ for every $x\in E^{**}$.

## Proof

The real line is complete. A Cauchy sequence in the maximum norm on $E$ is Cauchy in each real coordinate, and coordinatewise convergence gives convergence in the maximum norm, so $E$ is complete as well. Let $p\colon E\to F$ be $p(u,v)=u$ and $i\colon F\to E$ be $i(r)=(r,0)$. Both are linear, with $|p(u,v)|\leq\|(u,v)\|$ and $\|i(r)\|=|r|$. They satisfy $p\circ i=\mathrm{id}_F$. Define
$$
d\colon F^*\to E^*,\qquad d(a)=a\circ p,
\qquad
e\colon E^*\to F^*,\qquad e(c)=c\circ i.
$$
Precomposition by a bounded linear map is bounded and linear on the corresponding duals, by the operator norm bound for compositions. In particular, $e(d(a))=a$ for every $a\in F^*$. Define $T(x)=x\circ d$. The same norm bound makes $T$ norm-continuous and linear. For each $y\in F^{**}$, the bounded linear functional $x=y\circ e$ belongs to $E^{**}$ and satisfies $T(x)(a)=y(e(d(a)))=y(a)$ for every $a\in F^*$. Thus $T$ is surjective.

Let $I\colon\mathbb R\to\mathbb R$ be the identity functional and let $v_1\in F^{**}$ be evaluation at $1$, so $v_1(a)=a(1)$. Evaluation at $1$ is bounded since $|a(1)|\leq\|a\|$. Every $a\in F^*$ satisfies $a(r)=r a(1)$ by real linearity, so $a=a(1)I$. It follows that
$$
T(x)(a)=x(d(a))=a(1)x(d(I)),\qquad T(x)=x(d(I))v_1.
$$
The scalar function $x\mapsto x(d(I))$ is weak-star continuous by continuity of evaluation at the fixed functional $d(I)\in E^*$. Scalar multiplication by the fixed vector $v_1$ is continuous into the weak-star topology, since its evaluation at each $a\in F^*$ is the continuous scalar function $s\mapsto s a(1)$. The displayed formula therefore gives the required weak-star continuity.

Let $b\in E^{**}$ be evaluation at $(0,1)$, which is bounded by the operator norm of the argument functional since $\|(0,1)\|=1$. For every $a\in F^*$,
$$
T(b)(a)=b(d(a))=a(p(0,1))=a(0)=0.
$$
Thus $T(b)=T(0)$. The second-coordinate projection $q(u,v)=v$ belongs to $E^*$ since $|q(u,v)|\leq\|(u,v)\|$. It satisfies $b(q)=1$, so $b\ne 0$. Hence $T$ fails to be injective. For any map $g$ satisfying $g(Tx)=x$ for all $x$, equality $T(x)=T(y)$ would give $x=g(Tx)=g(Ty)=y$. This contradicts the two distinct elements $b$ and $0$ with the same image.

## Lean statements

- `OMA.S_mo_373265.main` is the universal assertion that for real Banach spaces $E,F$, every surjective norm-continuous linear map $E^{**}\to F^{**}$ that is also weak-star continuous has a weak-star continuous left inverse. [Lean statement](statement.lean)
- `mo373265_projection` constructs a surjective, noninjective norm-continuous linear map from the bidual of $\mathbb R\times\mathbb R$ to the bidual of $\mathbb R$ and proves its weak-star continuity. `OMA.disproof` negates the universal assertion by applying it to this map and deriving injectivity from the left-inverse identity. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/373265>) — T. Milva  
Formal statement — from LeftToSolve's open-math-agents repository (commit 7fb542724604139307b4f3306ddd2ad5cde9de5c)
