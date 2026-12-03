# The minimum dot product of unit vectors in the nonnegative orthant is zero in dimension at least two

## Source and exact scope

The MathOverflow problem *Iterating projections to random halfspaces*, credited in the catalogue to Daniel Paleka, starts with $S=\mathbb R^n$. At each of $L$ steps it chooses a random orthonormal basis $u_1,\ldots,u_n$ and replaces $S$ by its image under orthogonal projection onto the cone of nonnegative linear combinations of that basis. The problem asks for the minimum dot product of two unit vectors in the resulting set and whether it is bounded away from zero with high probability in $n$. It focuses on $L=O(1)$ and also asks about $L=o(n)$. [Source problem](https://mathoverflow.net/questions/381732)

The upstream repository records the statement at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox). In Lean, the coordinates are indexed by $0,\ldots,n-1$. The cone is the nonnegative orthant $C_n=\{x\in\mathbb R^n:x_i\ge0\text{ for every }i\}$, the dot product is $x\cdot y=\sum_{i=0}^{n-1}x_i y_i$, and a vector is a unit vector if $x\cdot x=1$.

In dimensions two and higher, two vectors in a fixed nonnegative orthant always have a dot product of zero or more, regardless of their lengths. A pair of perpendicular unit vectors attains zero. This checked theorem is a supporting result for the source problem. The geometric argument below applies it to determine the minimum after one projection for every choice of the first basis.

**Theorem.** For every natural number $n\ge2$, all $x,y\in C_n$ satisfy $x\cdot y\ge0$. For each such $n$, there exist $x,y\in C_n$ with $x\cdot x=y\cdot y=1$ and $x\cdot y=0$. Consequently, zero is the attained minimum dot product among pairs of unit vectors in $C_n$.

## Proof

Fix $n\ge2$. For any $x,y\in C_n$, each coordinate satisfies $x_i\ge0$ and $y_i\ge0$, so $x_i y_i\ge0$. Summing these inequalities gives $x\cdot y\ge0$.

For an index $a\in\{0,\ldots,n-1\}$, let $e_a$ have coordinate $1$ at $a$ and coordinate $0$ elsewhere. To check orthant membership for an arbitrary coordinate $i$, Lean splits on $i=a$. Numeric normalization proves $0\le1$ in the equal case and $0\le0$ in the unequal case.

For any indices $a,b\in\{0,\ldots,n-1\}$, the term $(e_a)_i(e_b)_i$ vanishes for every $i\ne a$ since its first factor is zero. Since $a$ belongs to the indexing set, the finite sum equals its term at $a$, namely $1\cdot(e_b)_a$. This is $1$ if $a=b$ and $0$ otherwise.

The hypothesis $n\ge2$ guarantees that $0$ and $1$ are valid coordinate indices. They are distinct because their underlying natural numbers are distinct. Thus $e_0$ and $e_1$ belong to $C_n$, satisfy $e_0\cdot e_0=e_1\cdot e_1=1$, and have $e_0\cdot e_1=0$. They attain the lower bound.

### Application to one projection

Fix an orthonormal basis and let $C$ be its cone of nonnegative linear combinations. Projection onto $C$ has values in $C$, and each point of $C$ projects to itself because it is the unique point at distance zero from itself. The image of $\mathbb R^n$ is therefore all of $C$. Taking coordinates in the chosen basis sends $C$ onto $C_n$ and preserves dot products and unit lengths by orthonormality. For $n\ge2$, the minimum after one projection is zero for every first basis. For any $c>0$, the probability that the one-step minimum is at least $c$ is zero.

## Lean statements

- `OMA.S_mo_381732.cone` defines membership in the nonnegative orthant, and `OMA.S_mo_381732.dot` defines the finite sum of coordinatewise products.
- `OMA.S_mo_381732.main` states nonnegativity for all pairs of orthant vectors and attainment by a pair of unit vectors for every natural number $n\ge2$. [Lean statement](statement.lean)
- `OMA.S_mo_381732.orthantAxis` defines $e_a$, `OMA.S_mo_381732.orthantAxis_mem` proves orthant membership, and `OMA.S_mo_381732.orthantAxis_dot` gives the dot product for equal and distinct indices.
- `OMA.solution` proves the assertions in `OMA.S_mo_381732.main` by summing nonnegative products and using the coordinate vectors at indices $0$ and $1$. [Lean proof](proof.lean)
