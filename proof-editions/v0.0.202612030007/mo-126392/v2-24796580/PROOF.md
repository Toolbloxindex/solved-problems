# A counterexample to recursive presentability passing to the outer automorphism group

## Source and exact scope

The [2013 MathOverflow problem](https://mathoverflow.net/questions/126392) asks whether a finitely generated recursively presented group must have a recursively presented outer automorphism group. A recursive presentation here has a recursively enumerable set of relator words, meaning that an algorithm can list the relators. On the outer automorphism side the allowed alphabet can be finite or countably infinite. The outer automorphism group is the quotient of all automorphisms by the inner automorphisms.

**Counterexample.** There is a group with a recursive presentation on five generators whose outer automorphism group has no recursive presentation on a finite or countably infinite alphabet.

## Proof outline

The complete argument, including the coding of relator words and the linear-algebra computations in the reverse implication, is in the checked Lean proof.

### The group and the arithmetic condition

Enumerate the partial recursive programs and let $H(n,i)$ mean that the $n$th program is detected halting on input zero within the bounded evaluation indexed by $i$. Use the enumerable distance sets
$$
A=\{4^i:i\ge0\},\qquad B=\{4^i+2\cdot4^n:H(n,i)\text{ is false}\}.
$$
The pair $(i,n)$ is uniquely determined by the base-four digits of its sum, including the digit three when $i=n$. Consequently $A+2\cdot 4^n\subseteq B$ holds exactly when the program never halts. The set of shifts $k$ with $A+k\subseteq B$ therefore cannot be recursively enumerable.

Take four families of generators $g_{a,j}$, $0\le a\le3$, $j\in\mathbb Z$. Impose cubes and triple commutators as relators for all words, so the resulting base group has exponent three and central commutators. Also impose $[g_{1,j},g_{2,j+d}]=1$ for $d\in A$ and $[g_{0,j},g_{2,j+d}]=1$ for $d\in B$. Let $G$ be its semidirect product with $\mathbb Z$ acting by uniform shift of $j$. Replacing $g_{a,j}$ by the conjugate of $g_{a,0}$ by the $j$th power of the shift gives a presentation on the four zeroth generators and the shift. The formal proof builds the two maps between the presentations, checks them on generators, and verifies that the substituted relator words can be enumerated.

### Equations in the outer automorphism group

Use automorphisms $D,S,T,X,Y$ that act only on family $3$: $D$ multiplies $g_{3,j}$ on the right by $g_{2,j+1}$, $S$ shifts this family by one, and $T,X,Y$ multiply on the right by $g_{2,j},g_{1,j},g_{0,j}$, respectively. All commute with the uniform shift, so they extend to $G$. Use bars for their outer classes. The checked equivalence is
$$
A+k\subseteq B
\quad\Longleftrightarrow\quad
\exists f,\ 
f\bar D=\bar D f,\quad f\bar S=\bar S f,\quad f\bar T=\bar T f,\quad
f\bar X=(\bar S^k\bar Y\bar S^{-k}\bar X)f.
$$
For the forward implication, the automorphism multiplying $g_{1,j}$ on the left by $g_{0,j-k}$ preserves the defining commutators by $A+k\subseteq B$. It has inverse obtained by using the inverse multiplier. The four displayed identities follow on the generator families, where Lean checks the four finite family cases for each substitution.

For the converse, the base group is characteristic, being exactly the elements whose cubes are the identity. Its abelianization is the free $\mathbb F_3$-space on the four indexed families, since the base relators impose no extra linear relations. On this space every inner automorphism of $G$ acts by a uniform shift. In the identities involving $D,T,X$ the corresponding linear marks, and the product of the shifted $Y$ mark with the $X$ mark, have cubes equal to the identity and commute with the uniform shift. Taking cubes removes the possible shift factor: a uniform shift whose third power is trivial must itself be trivial. Thus these three identities hold on the vector space for the linear action of any lift $f$.

The $T$ identity gives the image of the family-$2$ basis vector at index $j$ by copying the family-$3$ coordinates of the image of the family-$3$ vector at index $j$ into family $2$. The $D$ identity ties successive copies to a one-step shift. In particular there is a nonzero coefficient at $(3,l)$ in the image of the vector $(3,0)$ by invertibility, and that same coefficient appears at $(2,l+d)$ in the image of $(2,d)$. The $X$ identity puts the same coefficient at $(0,l-k)$ in the image of $(1,0)$. If $d\in A$ but $d+k\notin B$, the base maps to the three-coordinate Heisenberg group over $\mathbb F_3$, retaining only generators $(0,l-k)$ and $(2,l+d)$. None of the imposed commutators between these two generators kills their Heisenberg commutator, since their distance is $d+k$. The images of $g_{1,0},g_{2,d}$ under the lifted automorphism must commute, but the two nonzero coefficients just found give a nonzero Heisenberg commutator: the family-$0$ coefficient in the second image is zero by the $T$ identity. This contradiction proves the reverse implication.

Finally, in any recursively presented group, equality of words is recursively enumerable by searching for finite products of conjugates of enumerated relators and their inverses, and checking equality in the free group. Choose word representatives of the five fixed outer classes. Enumerating witnesses $f$ and certificates for the four equalities would then enumerate the forbidden set of shifts. This rules out the proposed presentation.

## Lean statements

OMA.S_mo_126392.main states the existence of a finite-alphabet recursively presented group with no allowed recursive presentation of its outer automorphism group. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030021/results/mo-126392/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030021/results/mo-126392/proof.lean)
