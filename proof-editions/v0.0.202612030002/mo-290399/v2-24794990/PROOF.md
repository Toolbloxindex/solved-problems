# Topological irreducibility of the strong dual implies topological irreducibility over the p-adics

## Source and exact scope

[MathStudent's MathOverflow problem (2018)](https://mathoverflow.net/questions/290399) asks whether irreducibility of the strong dual of an infinite-dimensional locally convex representation over $\mathbb Q_p$ implies irreducibility of the representation. Here local convexity means that zero has a neighborhood basis of open $\mathbb Z_p$-submodules. The strong dual $V'$ is the continuous $\mathbb Q_p$-linear dual with the topology of uniform convergence on bounded sets. Its action is $(x\cdot f)(v)=-f(x\cdot v)$. Topological irreducibility means that the space is nonzero and its only closed invariant linear subspaces are zero and the whole space.

**Theorem.** For any prime $p$, let $\mathfrak g$ be a Lie algebra over $\mathbb Q_p$ and $V$ an infinite-dimensional Hausdorff topological $\mathbb Q_p$-vector space with the local convexity just specified. Suppose $V$ is a $\mathfrak g$-module and the linear action of each $x\in\mathfrak g$ is continuous. If $V'$ is topologically irreducible under the dual action, then $V$ is topologically irreducible.

## Proof

First we show that a closed linear subspace $W\subset V$ and any $v\notin W$ can be separated by a continuous linear functional equal to zero on $W$ and one at $v$. The set of $u$ with $v-u\notin W$ is a neighborhood of zero, so it contains an open $\mathbb Z_p$-submodule $U$. On $W+\mathbb Q_pv$, let $f(w+av)=a$. This is well-defined because $v\notin W$. It has norm at most one at each point of its domain in $U$. Otherwise $w+av\in U$ with $|a|_p>1$ would imply $u=a^{-1}(w+av)\in U$, since $|a^{-1}|_p<1$. Then $v-u=-a^{-1}w\in W$, contrary to the choice of $U$.

We extend a partial linear functional $f$ on a subspace $D$ while keeping the bound $|f|\le1$ on $D\cap U$. For $x\notin D$, a value $t$ at $x$ must satisfy
$$
|f(w)+at|_p\le1\quad\text{whenever }w\in D,\quad w+ax\in U.
$$
The case $a=0$ is already satisfied. For $a\ne0$ each constraint is a nonempty compact ball, an affine image of the compact unit ball in $\mathbb Q_p$. If $(w,a)$ and $(w',b)$ give two constraints with $0<|a|_p\le |b|_p$, then $c=a/b$ lies in $\mathbb Z_p$ and $w-cw'\in D\cap U$. Therefore
$$
f(w)+at=f(w-cw')+c(f(w')+bt).
$$
By the ultrametric inequality the constraint with coefficient $b$ implies the one with coefficient $a$. The balls are nested and have the finite intersection property, so compactness gives a simultaneous choice of $t$. If there are no constraints with $a\ne0$, take $t=0$. The extension to $D+\mathbb Q_px$ then satisfies the bound. A chain of bounded extensions of the starting functional has an upper bound given by its union. Zorn's lemma gives a maximal extension, which the one-vector argument shows must be defined on all of $V$.

The resulting linear functional $F$ is continuous at zero: given $\varepsilon>0$, choose $a\in\mathbb Q_p$ with $0<|a|_p<\varepsilon$. On the open neighborhood $aU$, $|F|\le |a|_p$. Linearity gives continuity everywhere, completing separation.

Now let $W$ be any closed invariant subspace of $V$. Its annihilator $W^\perp=\{f\in V':f|_W=0\}$ is closed in $V'$ because evaluation at each fixed $w$ is continuous in the strong-dual topology, a singleton being bounded. It is invariant because $(x\cdot f)(w)=-f(x\cdot w)$ and $x\cdot w\in W$. By the hypothesis on $V'$, the annihilator is zero or the whole dual. If it is zero, separation shows there is no point outside $W$, so $W=V$. If it is all of $V'$, a nonzero $w\in W$ could be separated from the closed zero subspace, contradicting the vanishing of every functional at $w$. Thus $W=0$ in this case. Since $V$ is infinite-dimensional, it is nonzero, proving its topological irreducibility.

## Lean statements

`OMA.S_mo_290399.main` states the irreducibility implication. `OMA.Mo290399.exists_extension_value` and `OMA.Mo290399.exists_bounded_total` prove the extension steps, and `OMA.Mo290399.separates` gives the separating functional. `OMA.solution` applies separation to the annihilator. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-290399/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-290399/proof.lean)
