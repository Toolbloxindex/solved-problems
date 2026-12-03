# A counterexample to finite flat extension of separated étale maps

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/323186) (2019).

**Counterexample.** A finitely presented separated étale map to an affine scheme need not factor as an open immersion followed by a finite flat map. The example is a double cover of the punctured quadric cone over $\mathbb Q$, considered as a map to the entire cone.

## Proof

### The cover and its failure of flatness at the vertex

Set $R=\mathbb Q[x,y]$, $A=R[z]/(z^2-xy)$, and $B=R[s,t]/(s^2-x,t^2-y)$. Make $B$ an $A$-algebra by $z\mapsto st$. It is free over $R$ with basis $1,s,t,st$, so these generators also make it finite over $A$. Write $U=D(x)\cup D(y)\subset\operatorname{Spec}A$ and let $X$ be its inverse image in $\operatorname{Spec}B$. The complement of $U$ is the cone vertex, since a prime containing $x$ and $y$ must also contain $z$. Over $D(x)$, the algebra is obtained by adjoining $s$ with $s^2=x$ and setting $t=z/s$. The derivative $2s$ is invertible there, so this is finite étale. Over $D(y)$ use $t$ instead. Hence $X\to U$ is finite étale, and $X\to\operatorname{Spec}A$ is étale, separated and finitely presented. Here the open immersion of $U$ is quasi-compact and the displayed algebras have finite presentations.

The algebra $B$ fails to be flat over $A$. There is a relation $zs-xt=0$. If $B$ were flat, the flatness criterion for relations would express $(s,t)$ as a finite $B$-linear combination of pairs $(p_j,q_j)\in A^2$ with $zp_j-xq_j=0$. Send $x,y$ to zero and $z$ to $\epsilon$ in $\mathbb Q[\epsilon]/(\epsilon^2)$. The relations imply that the constant term of every $p_j$ in this specialization vanishes. Under the specialization of $B$ given by $s\mapsto\epsilon$, $t\mapsto0$, both $x,y$ and $z$ go to zero, so every $p_j$ maps to zero. The first coordinate of the proposed expression for $(s,t)$ would therefore send $s$ to zero, contradicting $s\mapsto\epsilon$.

### Why a finite flat extension would give flatness

For an $R$-flat algebra $C$, the restriction of global functions on $\operatorname{Spec}C$ to $D(x)\cup D(y)$ is an isomorphism. Indeed the sequence with maps

$$
0\longrightarrow R\longrightarrow R_x\oplus R_y\longrightarrow R_{xy}
$$

is exact at the first two nonzero terms. This follows by clearing denominators and using that $x,y$ are distinct prime elements. Tensor with the flat module $C$ and use the equalizer for sections on the union of the two principal opens. Applying this to $B$ identifies $\Gamma(X,\mathcal O_X)$ with $B$.

Suppose $X\to\operatorname{Spec}A$ factors through an open immersion into a finite flat $A$-scheme $Z=\operatorname{Spec}C$. The algebra $A$ is free over $R$, so $C$ is flat over $R$. The same restriction argument identifies the global functions on the inverse image $Z_U$ of $U$ with $C$. The induced immersion $X\to Z_U$ is both open and closed. It is closed because $X$ is finite over $U$ and $Z_U$ is separated over $U$. Its graph in $X\times_U Z_U$ is closed, and projection to $Z_U$ is finite, so the immersion has closed image. A subset that is open and closed gives a product decomposition of the global section ring. Thus the restriction $C\to\Gamma(X,\mathcal O_X)=B$ is a factor projection, and $B$ is a direct summand of the flat $A$-module $C$. This contradicts the relation above.

## Lean statements

- `OMA.S_mo_323186.main` states the proposed factorization over a quasi-compact, quasi-separated base. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-323186/statement.lean).
- `OMA.disproof` uses the double cover over the punctured cone to disprove the proposed factorization. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-323186/proof.lean).
