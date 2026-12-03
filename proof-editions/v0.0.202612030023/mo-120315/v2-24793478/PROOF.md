# A counterexample to cancellation of $\mathbb Z$ for finitely generated torsion-free virtually abelian groups

## Source and exact scope

Henrik Rüping’s MathOverflow problem asks whether two nonisomorphic finitely generated, torsion-free, virtually abelian groups can become isomorphic after each is crossed with $\mathbb Z$. The post also asks whether a particular pair of semidirect products built from $\mathbb Z[t]/(t^5+1)$ is isomorphic. [MathOverflow problem 120315](https://mathoverflow.net/questions/120315)

The Lean statement, credited to @huddster2000, asserts that such groups exist. The proof answers the general existence question by constructing a pair of semidirect products. The isomorphism question about the pair proposed in the post lies outside the formal statement.

Torsion-free means that the identity is the only element of finite order. Virtually abelian means having an abelian subgroup of finite index. Crossing with $\mathbb Z$ means taking the direct product with the additive group of integers.

**Counterexample.** There exist groups $G$ and $H$, both finitely generated, torsion-free, and virtually abelian, such that there is no group isomorphism $G\cong H$ and there is a group isomorphism $G\times\mathbb Z\cong H\times\mathbb Z$.

## Proof

### Construction and group properties

Let $F=\mathbb Z/5\mathbb Z$ and write $\bar x$ for the residue of an integer $x$. Lean checks by computation that $5$ is prime, so $F$ is a field. Let

$$
A=\left\{v:F\to\mathbb Z\ \middle|\ \sum_{i\in F}v(i)=0\right\}.
$$

With pointwise operations, $A$ is a free abelian group of rank four. The four coordinates indexed by $1,2,3,4$ are arbitrary, and the coordinate at $0$ is the negative of their sum.

For $a\in F$, define $S_a v$ by $(S_a v)(i)=v(i+a)$. Translation permutes the five indices, so $S_a$ preserves the zero-sum condition. It is additive, $S_0$ is the identity, and $S_aS_c=S_{a+c}$, so $S_{-a}$ is its inverse. If $a\ne0$ and $S_av=v$, iterating the shift gives $v(na)=v(0)$ for every nonnegative integer $n$. Every residue is a multiple of $a$, since $F$ is a field. Thus $v$ is constant, and $5v(0)=0$ in $\mathbb Z$ forces $v=0$.

Set $L=A\times A^2\times A^4$ and $B=\mathbb Z^2$. For $k\in F$ and $b=(x,y)\in B$, put

$$
\chi_{1,k}(b)=k\bar x,\qquad
\chi_2(b)=\bar y,\qquad
\chi_{3,k}(b)=k\bar x+\bar y.
$$

Define $T_k(b)$ on $L$ by applying the shifts with these parameters to the blocks of one, two, and four copies of $A$, respectively. The three characters are additive, so the shift law gives $T_k(b+c)=T_k(b)T_k(c)$ and $T_k(0)=1$. This defines the semidirect product $G_k=L\rtimes_{T_k}B$, with multiplication

$$
(v,b)(w,c)=(v+T_k(b)w,b+c).
$$

We take $G=G_1$ and $H=G_2$.

The subgroups $L\times\{0\}$ and $\{0\}\times B$ are finitely generated, since they are free abelian of ranks $28$ and $2$. Their finite generating sets together generate $G_k$, because $(v,b)=(v,0)(0,b)$. The map $G_k\to F^2$ given by $(v,(x,y))\mapsto(\bar x,\bar y)$ is a surjective homomorphism, so its kernel has index $25$ by the coset correspondence with its image. On this kernel both base coordinates are multiples of $5$, all three characters vanish, and the multiplication is componentwise addition. Thus the kernel is abelian.

If $(v,b)$ has finite order, some positive power $n$ gives the identity. Projection to $B$ yields $nb=0$, hence $b=0$ since $B$ is torsion-free. With base zero, the same power has lattice coordinate $nv$. Each coordinate of $v$ is an integer, so $nv=0$ gives $v=0$. This verifies torsion-freeness.

### The isomorphism after crossing with $\mathbb Z$

In coordinates $(v,x,y,t)$ with $t$ in the extra integer factor, define

$$
G_1\times\mathbb Z\longrightarrow G_2\times\mathbb Z,\qquad
(v,x,y,t)\longmapsto(v,3x+5t,y,x+2t).
$$

The transformation on $(x,t)$ has determinant $3\cdot2-5=1$ and inverse $(x',t')\mapsto(2x'-5t',-x'+3t')$. The first target character is $2\overline{3x+5t}=\bar x$, the first source character. The second agrees because $y$ is unchanged, so their sums agree as well. The base and extra coordinates transform additively, and the matching characters give the same action on the lattice coordinate in the product formula. Thus the displayed bijection is a homomorphism.

### Recognizing the lattice from the group law

For $k=1,2$, an element $g=(v,b)$ satisfies

$$
b=0\quad\Longleftrightarrow\quad
\exists h\in G_k\ \ (gh)^5=h^5.
$$

To see this, first suppose all three characters of $b$ are nonzero. Write $g^5=(w,5b)$. All characters of $5b$ vanish, so $T_k(5b)$ is the identity. Comparing the lattice coordinates of $gg^5=g^5g$ gives

$$
v+T_k(b)w=w+v.
$$

Hence $w$ is fixed by $T_k(b)$, and each block is fixed by a nonzero shift. The shift calculation above gives $w=0$.

Now if $b=0$, take $h=(0,(1,1))$. Both $gh$ and $h$ have base $(1,1)$, where the characters have values $(k,1,k+1)$. For $k=1,2$ these are all nonzero in $F$. Thus the fifth powers have zero lattice coordinate and the same base. Conversely, an equality $(gh)^5=h^5$ projects to $5(b+c)=5c$ in $B$, where $c$ is the base of $h$. This implies $b=0$.

### Fixed ranks and the determinant obstruction

Suppose there is an isomorphism $e:G_1\to G_2$. The fifth-power characterization is preserved by $e$ and its inverse. It follows that $e$ restricts to an additive isomorphism $U:L\to L$ and induces an additive isomorphism $f:B\to B$ on the quotients by the lattice subgroups. In coordinates, $f(b)$ is the base of $e(0,b)$. Indeed, factoring $(v,b)$ as $(v,0)(0,b)$ shows that the base of the image depends only on $b$.

Write $e(0,b)=(u_b,f(b))$. Applying $e$ to the relation $(0,b)(v,0)=(T_1(b)v,0)(0,b)$ gives

$$
u_b+T_2(f(b))U(v)=U(T_1(b)v)+u_b.
$$

Cancelling $u_b$ shows that $U$ takes the lattice fixed by $T_1(b)$ isomorphically to the lattice fixed by $T_2(f(b))$. The inverse also intertwines the actions, so the fixed lattices have equal rank. Additive maps between these lattices are $\mathbb Z$-linear because they preserve integer multiples.

The fixed lattice of a shift is all of $A$ for the zero parameter and is zero for a nonzero parameter. The fixed lattice of $T_k(b)$ is the product of those fixed lattices over its blocks, so its rank is

$$
4\,\mathbf 1_{\chi_{1,k}(b)=0}
+8\,\mathbf 1_{\chi_2(b)=0}
+16\,\mathbf 1_{\chi_{3,k}(b)=0},
$$

where each indicator is $1$ when its subscript condition holds and $0$ otherwise. Rank adds over these finite products, as the bases of the factors together give a basis of the product. Dividing by $4$, the three indicators are the binary digits of the resulting integer. Accordingly, equality of ranks forces each character to vanish at the source base point exactly when the corresponding character vanishes at its image. Lean machine-checks the decoding by considering all $2^6=64$ pairs of triples of zero or nonzero statuses. Equal weighted sums occur only for matching triples.

Let the matrix of $f$ in the standard basis of $B$ have columns $f(1,0)$ and $f(0,1)$, and write its reduction over $F$ as $\begin{pmatrix}a&b\\c&d\end{pmatrix}$. Additivity makes these columns determine $f$ by integer linear combination. Since the matrix of $f^{-1}$ is also integral, its determinant multiplied by that of $f$ is $1$. Thus the determinant of $f$ is $1$ or $-1$, and $ad-bc$ must be $1$ or $-1$ in $F$.

At $(1,0)$ the second source character vanishes, so the second target character gives $c=0$. At $(0,1)$ the first source character vanishes, so the first target character gives $2b=0$, hence $b=0$. Finally the third source character vanishes at $(1,-1)$, so the third target character gives $2(a-b)+(c-d)=0$. Consequently $d=2a$ and $ad-bc=2a^2$. For $a=0,1,2,3,4$ in $F$, the values of $2a^2$ are respectively $0,2,3,3,2$. None is $1$ or $-1=4$. This contradiction rules out $e$.

Lean machine-checks the final test $2a^2\notin\{1,-1\}$ on all five elements of $F$. It also machine-checks the individual residue tests used above. In $F$, $5=0$, $2\cdot3=1$, and $2\ne0$. At $(1,1)$ the two triples $(1,1,2)$ and $(2,1,3)$ have all entries nonzero. For the source group, the second character at $(1,0)$, the first at $(0,1)$, and the third at $(1,-1)$ are all zero.

## Lean statements

- `OMA.S_mo_120315.IsTorsionFree` and `OMA.S_mo_120315.IsVirtuallyAbelian` define the two group properties. `OMA.S_mo_120315.main` states the existence of the counterexample. [Lean statement](statement.lean)
- In the namespace `OMA.Mo120315`, `augmentation` defines the zero-sum lattice and `augCoordinates` identifies it with four integer coordinates. `shift_fixed_zero` proves that a nonzero shift fixes only zero. `action` defines the three-block action and `ExampleGroup` forms the semidirect product.
- `modelFG`, `torsionFree`, and `virtuallyAbelian` verify the required group properties. `stableEquiv` gives the isomorphism after taking the direct product with the integers.
- `fifthVectorZero` proves the fifth-power calculation under the three nonvanishing hypotheses, and `recognizeVector` uses it to characterize the lattice subgroup for $k=1,2$. `baseEquiv` and `vecEquiv` give the induced additive isomorphisms on the base quotient and lattice. `intertwines` proves compatibility with the actions.
- `shiftRank` computes the rank for a single shift, `fixedRank` adds the contributions of the blocks, and `decodeRank` recovers the three vanishing conditions from the rank. `preservedLines` shows that the induced base map preserves the corresponding character kernels. `planeDet` gives the integer determinant restriction, and `noIsomorphism` proves that the two constructed groups are nonisomorphic.
- `OMA.solution` assembles these results to prove the statement of `OMA.S_mo_120315.main`. [Lean proof](proof.lean)
