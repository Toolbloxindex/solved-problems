# A rank-two counterexample to the prescribed spherical weights for $\mathrm{Sp}(n)$

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/200917) (2015).

**Counterexample.** For every subgroup $K$ of the compact group $\mathrm{Sp}(2)$, if a finite-dimensional continuous irreducible complex representation of highest weight $\varepsilon_1$ has a nonzero $K$-fixed vector, then so does one of highest weight $\varepsilon_1+\varepsilon_2$. Thus rank two already refutes the proposed existence of a closed subgroup with spherical highest weights exactly $k\varepsilon_1$ in every rank $n\ge2$.

## Proof

### From individual fixed vectors to a common fixed vector

Write $V=\mathbb C^4$ for the standard representation. Its quaternionic structure is an antilinear map $J$ with $J^2=-1$ that commutes with the group. Every group element is conjugate to a diagonal torus element with eigenvalues $t_1,t_2,t_1^{-1},t_2^{-1}$ on $V$. Such a basis can be built by choosing one unit eigenvector, pairing it with its $J$-image, and repeating on the invariant orthogonal complement.

Let $W$ have highest weight $\varepsilon_1$ and a nonzero $K$-fixed vector. The weights of $W$ must lie below $\varepsilon_1$, as must their signed permutations, since permutation and sign changes in the torus are realized by conjugation. For a weight $(a,b)$ the type $C_2$ order gives $a\le1$, $a+b\le1$ and $a+b$ odd. Applying the same inequalities after sign changes and interchange shows the only possibilities are $\pm\varepsilon_1,\pm\varepsilon_2$. For any $g\in K$, the eigenvalue-one space of its diagonal conjugate on $W$ is torus-invariant and decomposes into weight spaces. It therefore contains one of these four weights, so one of $t_1,t_2$ is one. Thus every $g\in K$ individually fixes a nonzero vector of $V$.

If $K$ is trivial, a common fixed vector is immediate. Otherwise choose $g\in K$ different from the identity. Its fixed space is a quaternionic line. For $h\in K$, take a nonzero vector $x$ fixed by $gh$ and write $y=(h-I)x=(g^{-1}-I)x$. If $y=0$, the common fixed vector $x$ and its $J$-image span the fixed space of $g$, so $h$ fixes that space. If $y\ne0$, the images of $h-I$ and $g^{-1}-I$ are quaternionic lines because both transformations have a nonzero fixed space. The lines coincide because they contain $y$ and $Jy$. For unitary operators the fixed space is the orthogonal complement of this image. Thus $h$ again fixes the fixed space of $g$. Any nonzero vector $v$ in that space is fixed by all of $K$.

### A fixed vector of a different highest weight

Let $\omega$ be the invariant symplectic bivector. The quotient $\bigwedge^2 V/\mathbb C\omega$ is five dimensional. Its torus weights are $\varepsilon_1+\varepsilon_2$, $\varepsilon_1-\varepsilon_2$, $-\varepsilon_1+\varepsilon_2$, $-\varepsilon_1-\varepsilon_2$ and $0$, each with a one-dimensional weight space. These weights are all below $\varepsilon_1+\varepsilon_2$ in type $C_2$. To see irreducibility, decompose an invariant subspace into torus weight lines. The Weyl group permutes the four nonzero weight lines transitively. In quaternionic coordinates let $e_i$ have weight $\varepsilon_i$ and put $f_i=Je_i$. The zero-weight line is represented by $e_1\wedge f_1-e_2\wedge f_2$. The real rotation through $\pi/4$ of the two coordinate lines, acting by the same rotation on the $e_i$ and $f_i$, sends this vector to $e_1\wedge f_2+e_2\wedge f_1$. Its inverse gives a nonzero zero-weight component from a nonzero weight line by unitarity. Thus a subspace containing any weight line contains all five.

The class of $v\wedge Jv$ is $K$-fixed. It is nonzero because $v$ and $Jv$ are independent, their wedge is decomposable, and in dimension four the nonzero bivector $\omega$ has nonzero square in $\bigwedge^4 V$. This yields the required spherical representation. Its highest weight has a nonzero second coordinate, so it cannot be a multiple of $\varepsilon_1$.

## Lean statements

- `OMA.S_mo_200917.main` states the prescribed spectrum for closed subgroups in every rank at least two. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-200917/statement.lean).
- `OMA.disproof` proves the rank-two obstruction. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-200917/proof.lean).
