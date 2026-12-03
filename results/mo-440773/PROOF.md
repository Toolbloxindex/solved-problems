# A real-valued function constant on connected components has finite range if there are finitely many components

## Source and exact scope

Calvin McPhail-Snyder’s MathOverflow problem asks whether the volumes of boundary-parabolic representations of the fundamental group of a finite-volume cusped hyperbolic $3$-manifold form a discrete or finite set, and whether the answer depends on the number of cusps or simplifies for link or knot complements. The proposed argument combines constancy of volume on each connected component of the representation space with finiteness of the number of components. [MathOverflow problem](https://mathoverflow.net/questions/440773)

The statement submitted by @Genbox appears in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

Assigning one real number to each connected component of a space with finitely many components yields only finitely many values across the space. This is a supporting result that justifies the final step of the proposed argument. Applying it to representation volume requires showing that the space of boundary-parabolic representations has finitely many connected components and that volume is constant on each of them.

For $y\in X$, write $C(y)$ for the connected component containing $y$.

**Theorem.** Let $X$ be a topological space with finitely many connected components. For every function $f\colon X\to\mathbb R$, if
$$
\forall x,y\in X,\qquad x\in C(y)\ \Longrightarrow\ f(x)=f(y),
$$
then $\{f(x):x\in X\}$ is finite.

## Proof

Let $Q$ be the set of connected components, viewed as the quotient of $X$ that identifies points in the same component. Write $[x]$ for the class of $x$ and define $g\colon Q\to\mathbb R$ by $g([x])=f(x)$. If $[x]=[y]$, then $C(x)=C(y)$. Since $x\in C(x)$, it follows that $x\in C(y)$. The hypothesis gives $f(x)=f(y)$, so $g$ is well defined.

The range of $g$ is finite because $Q$ is finite. For any value $v$ in the range of $f$, choose $x\in X$ with $v=f(x)$. Then $g([x])=v$, so $v$ belongs to the range of $g$. Thus the range of $f$ is finite as a subset of a finite set.

## Lean statements

- `OMA.S_mo_440773.main` states the finite-range theorem for real-valued functions that are constant on each connected component. [Lean statement](statement.lean)
- `OMA.solution` proves the theorem by lifting the function to the quotient of connected components and showing that the original range is contained in the finite range of the lifted function. [Lean proof](proof.lean)
