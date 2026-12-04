# Squared-length scaling, a lower bound, and a trivial kernel for square-lattice maps

## Source and exact scope

The MathOverflow problem *Selfsimilar lattices in* $\mathbb R^d$, credited in the catalogue to Mircea, asks for further examples or a classification of self-similar lattices in other dimensions. It gives the square lattice and the equilateral triangular lattice as examples in dimension two. [Source problem](https://mathoverflow.net/questions/330474)

The problem works with a full-rank lattice $\Lambda=A\mathbb Z^d$, scaled so that its shortest nonzero vectors have Euclidean length $1$. It calls $\Lambda$ self-similar if every nonzero $p\in\Lambda$ is a shortest nonzero vector of a sublattice $\Lambda'=|p|R\Lambda$ for some orthogonal map $R\in O(d)$.

The statement submitted by @Genbox appears in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. It gives a supporting result for the square lattice example already identified in the problem. A chosen nonzero lattice vector determines an integer map that multiplies each squared length by the squared length of that vector. The image of any nonzero input is at least as long as the chosen vector, and the origin is the only input sent to the origin.

**Theorem.** For every $(a,b)\in\mathbb Z^2\setminus\{(0,0)\}$, the map $T(m,n)=(am-bn,bm+an)$ on $\mathbb Z^2$ has the following three properties.

1. For all $(m,n)\in\mathbb Z^2$,
   $$
   (am-bn)^2+(bm+an)^2=(a^2+b^2)(m^2+n^2).
   $$
2. For all $(m,n)\in\mathbb Z^2\setminus\{(0,0)\}$,
   $$
   a^2+b^2\le (am-bn)^2+(bm+an)^2.
   $$
3. For all $(m,n)\in\mathbb Z^2$, if $T(m,n)=(0,0)$, then $(m,n)=(0,0)$.

## Proof

For any nonzero integer pair $(x,y)$, we have $x^2+y^2\ge 1$. If $x\ne 0$, then $x^2$ is a positive integer and $y^2$ is nonnegative. If $y\ne 0$, then $y^2$ is a positive integer and $x^2$ is nonnegative. Lean uses nonnegativity of squares and nonvanishing of powers of nonzero integers, then obtains the bound by integer arithmetic.

Expanding the two squares gives
$$
\begin{aligned}
(am-bn)^2+(bm+an)^2
&=a^2m^2-2abmn+b^2n^2+b^2m^2+2abmn+a^2n^2\\
&=(a^2+b^2)(m^2+n^2).
\end{aligned}
$$
Lean checks this identity by polynomial normalization. For a nonzero pair $(m,n)$, the bound above gives $1\le m^2+n^2$. Multiplication by the nonnegative integer $a^2+b^2$ preserves the inequality. The identity then gives assertion 2.

Now suppose both image coordinates vanish. If $(m,n)$ were nonzero, assertion 2 would yield $a^2+b^2\le 0^2+0^2=0$. Since $(a,b)$ is nonzero, the initial bound gives $1\le a^2+b^2$, a contradiction. Thus $(m,n)=(0,0)$.

### The square-lattice example

For $p=(a,b)\in\mathbb Z^2\setminus\{(0,0)\}$, extend $T$ to a real linear map with columns $(a,b)$ and $(-b,a)$. Their dot product is $-ab+ba=0$, and both have length $|p|=\sqrt{a^2+b^2}>0$. Dividing the columns by $|p|$ gives an orthonormal basis, so $R=|p|^{-1}T$ lies in $O(2)$. The columns of $T$ are integral and linearly independent. Their integer span is therefore a full-rank sublattice $T\mathbb Z^2=|p|R\mathbb Z^2$ of $\mathbb Z^2$.

The square lattice is normalized because its nonzero vectors have squared length at least $1$ by the initial bound, and $(1,0)$ has length $1$. The map sends $(1,0)$ to $p$. Every nonzero vector in the image lattice is the image of a nonzero input because $T(0,0)=(0,0)$. Assertion 2 gives squared length at least $|p|^2$ for each such vector, so $p$ is a shortest nonzero vector of this sublattice, as required by the source definition.

## Lean statements

- `OMA.S_mo_330474.main` states the squared-length identity, the lower bound for nonzero inputs, and the trivial-kernel property for each nonzero integer pair $(a,b)$. [Lean statement](statement.lean)
- `OMA.solution` proves the type of `OMA.S_mo_330474.main`. It uses the local bound `normLower` for nonzero integer pairs, proves the identity in `scale` and the lower bound in `shortest`, then applies `shortest` to prove the trivial-kernel property. The proof file credits @Toolbloxindex. [Lean proof](proof.lean)
