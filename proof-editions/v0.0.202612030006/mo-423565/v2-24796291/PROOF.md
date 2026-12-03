# A finite-dimensional Lie transformation group containing the affine line group is affine

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/423565) (2022).

**Theorem.** If the image of a jointly smooth, faithful action of a Hausdorff, second-countable, finite-dimensional real Lie group on $\mathbb R$ contains all maps $x\mapsto ax+b$ with $a\ne0$, its image consists exactly of those maps.

## Proof

Let $V$ be the finite-dimensional real space of infinitesimal vector fields of the action, identified with their smooth coefficient functions on the line. It is invariant under pushforward by every group element. Since all translations and dilations occur in the action, $V$ is invariant under the substitutions $x\mapsto x+b$ and $x\mapsto ax$ for $a\ne0$, after absorbing their constant derivative factors.

This space cannot be zero. Otherwise the orbit map of any point would have zero differential and would be constant on each connected component of the group. A second-countable manifold has at most countably many components, but the translations alone give an uncountable orbit. Choose a nonzero coefficient function and translate it so its value at zero is nonzero. Its dilations with scale tending to zero converge pointwise to a nonzero constant. The space $V$ is closed under pointwise limits: evaluations at finitely many points can be chosen to determine all coefficients in any basis of $V$. Thus the constant function $1$ belongs to $V$.

Taking difference quotients of translates shows differentiation preserves $V$. Write $D$ for differentiation and $S_a f(x)=f(ax)$. By finite dimensionality, the operators $I,D,D^2,\ldots$ obey a finite relation $\sum_j c_j D^j=0$ with at least one $c_j\ne0$. Because $S_a^{-1}D^j S_a=a^jD^j$ for $a\ne0$, we also have $\sum_j c_j a^j D^jf(x)=0$ for every $f\in V$ and $x\in\mathbb R$. This polynomial in $a$ vanishes for all nonzero real $a$, so every coefficient vanishes. Taking an index with $c_j\ne0$ gives $D^jf=0$ for every $f$, and repeated integration makes every coefficient function a polynomial.

If $g$ acts by the diffeomorphism $h$, push forward the unit constant field by $h$ and by $h^{-1}$. The resulting polynomial coefficients $P,Q$ satisfy $P(h(x))=h'(x)$ and $Q(x)=(h^{-1})'(x)$. Thus $P(h(x))Q(x)=1$. If $Q$ is constant then surjectivity makes $P$ constant. If both polynomials were nonconstant, each would have absolute value at least $2$ outside a sufficiently large bounded interval. Choose $B$ with $|Q(x)|\ge2$ for $|x|\ge B$, and choose $h(x)$ larger than both the threshold for $P$ and the maximum of $h$ on $[-B,B]$. Such an $x$ exists by surjectivity and has $|x|>B$. The product then has absolute value at least $4$, a contradiction. Therefore $P$ is a nonzero constant and $h$ is affine. This applies to every group element.

## Lean statements

- `OMA.S_mo_423565.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-423565/statement.lean).
- `OMA.disproof` refutes that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-423565/proof.lean).
