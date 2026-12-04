# A counterexample to the generator bound for ideals with an embedded maximal prime

## Source and exact scope

The MathOverflow problem asks whether an ideal in a complex formal power series ring must have at least as many generators as the ring has variables when the punctured spectrum of the quotient is integral and the maximal ideal is an associated prime of the quotient. The catalogue credits SeanC for the problem. The formalization uses the statement from LeftToSolve's open-math-agents repository (commit e61e86bef86176b0eb2b0ba4987c83a481f344eb). [MathOverflow problem 490031](https://mathoverflow.net/questions/490031)

The proposed bound fails. Three generators suffice in the example below, even though removing the closed point leaves a nonempty integral scheme and the closed point is an embedded associated prime. The example answers the lower-bound question in the problem.

Write $\mu(I)$ for the minimal number of generators of $I$. By Nakayama's lemma, this is $\dim_{\mathbb C}(I/\mathfrak m I)$, and Lean expresses it as the span finrank of $I$. The punctured spectrum is nonempty and irreducible exactly when $\sqrt I$ is prime and distinct from $\mathfrak m$. Indeed, if the punctured spectrum is nonempty, every minimal prime over $I$ lies in it and gives a generic point of an irreducible component. At a prime $Q$ containing $I$, reducedness of the local ring is equivalent to $IR_Q=(\sqrt I)R_Q$, since radicals commute with localization. The multiplier condition below expresses this equality.

**Counterexample.** In $R=\mathbb C[[x,y,z,w]]$ with maximal ideal $\mathfrak m$, let
$$
I=(xw-yz,\ x^3-y^2w,\ w^3-xz^2).
$$
Then $P=\sqrt I$ is prime and $P\ne\mathfrak m$. For every prime ideal $Q$ containing $I$ with $Q\ne\mathfrak m$ and every $a\in P$, there exists $s\in R\setminus Q$ with $sa\in I$. Also $\mathfrak m\in\operatorname{Ass}_R(R/I)$, and $\mu(I)\le 3<4$.

## Proof

### The parametrization and its kernel

Let $R=\mathbb C[[x,y,z,w]]$ and $\mathfrak m=(x,y,z,w)$. Write
$$
f=xw-yz,\qquad p=x^3-y^2w,\qquad q=w^3-xz^2,\qquad
g=x^2z-yw^2.
$$
Set $I=(f,p,q)$ and $P=(f,p,q,g)$. Define a substitution homomorphism
$\phi\colon R\to \mathbb C[[u,v]]$ by
$$
(x,y,z,w)\longmapsto (uv^3,v^4,u^4,u^3v).
$$
All four images have zero constant term, so formal power series substitution is defined. More explicitly, $x^ay^bz^cw^k$ maps to $u^Wv^{4D-W}$, where $D=a+b+c+k$ is the total degree and $W=a+4c+3k$. Each coefficient after substitution is a finite sum because a target monomial of total degree $4D$ can only receive contributions from source monomials of degree $D$. The two terms in each of $f,p,q,g$ have matching $(D,W)$, respectively $(2,4)$, $(3,3)$, $(3,9)$ and $(3,6)$. Thus $P\subseteq\ker\phi$.

To prove the reverse inclusion, first compare monomials in $R/P$. The four binomials allow the replacements
$$
xw\longmapsto yz,\qquad x^3\longmapsto y^2w,\qquad
w^3\longmapsto xz^2,\qquad x^2z\longmapsto yw^2
$$
on any divisible monomial. Each preserves $(D,W)$ and decreases the nonnegative integer $4a+3k$ by $7,9,5,2$, respectively. Applying available replacements until none remains therefore produces a monomial $x^ay^bz^cw^k$ with
$$
a,k\le 2,\qquad a=0\text{ or }k=0,\qquad a=2\implies c=0.
$$
Such a monomial is uniquely determined by $(D,W)$. The possibilities for $(a,k)$ and their weights are

| $(a,k)$ | $W$ |
| --- | --- |
| $(0,0)$ | $4c$ |
| $(1,0)$ | $4c+1$ |
| $(2,0)$ | $2$ |
| $(0,1)$ | $4c+3$ |
| $(0,2)$ | $4c+6$ |

The only shared residue modulo $4$ occurs in the third and fifth rows, and their weights are distinct since $4c+6\ge 6$. Once the row is determined, $W$ fixes $c$ and $D$ fixes $b$. Lean splits on the two monomials' $x$- and $w$-exponents, each in $\{0,1,2\}$. Each monomial has one of the five pairs in the table, with $c=0$ in the third row and the $y$- and $z$-exponents otherwise arbitrary nonnegative integers. For each pair of rows, Lean uses the equalities of degree and weight to rule out different rows and to force equality of all four exponents within the same row. It follows that source monomials with the same image under $\phi$ have the same class in $R/P$.

Now suppose $h\in\ker\phi$. For any nonnegative integer $N$, let $h_{<N}$ be the finite sum of its terms of total degree less than $N$. Group its terms by their image monomial. Every full group for a given image is contained in the truncation if any member is, because the image fixes the source total degree. The sum of the coefficients in each group is the corresponding coefficient of $\phi(h)$ and is zero. In $R/P$, all monomials in the group have the same class, so the group contributes zero there as well. Hence $h_{<N}\in P$.

For each $n\ge 1$, every monomial of $h-h_{<4n}$ has some exponent at least $n$, since otherwise its total degree would be less than $4n$. Assign each such term to one variable with exponent at least $n$, and factor out the $n$th power of that variable in its group. The resulting four groups are powers of the variables times formal power series, so $h-h_{<4n}\in\mathfrak m^n$. The same grouping with $n=1$ shows that the variables generate the ideal of series with zero constant term, which is maximal because a series is a unit exactly when its constant term is nonzero.

The class of $h$ thus belongs to $\mathfrak m^n(R/P)$ for every $n$. The Krull intersection theorem gives $\bigcap_{n\ge1}\mathfrak m^n(R/P)=0$, since $R$ is a Noetherian local ring, $\mathfrak m$ is its maximal ideal, and $R/P$ is a finitely generated $R$-module. This proves $P=\ker\phi$. The target of $\phi$ is a domain and $\phi(1)=1$, so $P$ is prime. All generators of $P$ have zero constant term, so $P\subseteq\mathfrak m$. The containment is strict because $x\in\mathfrak m$ has nonzero image $uv^3$.

### The embedded prime and the punctured spectrum

The coefficient of $x^2z$ vanishes on $I$. Indeed, a product of an arbitrary power series with a monomial can contribute to that coefficient only when the monomial divides $x^2z$. The machine-checked test covers the six monomials $xw,yz,x^3,y^2w,w^3,xz^2$ of the three generators. In that order the exponents of $w,y,x,y,w,z$ exceed the corresponding exponents of $x^2z$, so all six fail the divisibility test. Each multiple of a generator therefore has coefficient zero, and linearity gives the same for $I$. The coefficient of $x^2z$ in $g$ is $1$, since $yw^2$ has a different $y$-exponent. If $g$ belonged to $I$, these coefficients would give $1=0$, which Lean rules out in $\mathbb C$ by numerical normalization. Thus the class of $g$ in $R/I$ is nonzero.

Expanding the binomials gives the identities
$$
\begin{aligned}
xg&=zp-ywf, & yg&=wp-x^2f,\\
zg&=w^2f-xq, & wg&=xzf-yq.
\end{aligned}
$$
All four variable multiples lie in $I$. The annihilator of the class of $g$ thus contains $\mathfrak m$. It is proper because the class is nonzero, so maximality makes it exactly $\mathfrak m$. This exhibits $\mathfrak m$ as an associated prime of $R/I$. Also $g\in\mathfrak m$, so $g^2\in I$. Consequently $P=(I,g)\subseteq\sqrt I$. The reverse inclusion holds since $I\subseteq P$ and $P$ is prime. This proves $\sqrt I=P$, and the strict inclusion $P\subsetneq\mathfrak m$ shows that the maximal associated prime is embedded.

Let $Q$ be any prime containing $I$ with $Q\ne\mathfrak m$. Because $Q$ is proper and $\mathfrak m$ is maximal, there is some $s\in\mathfrak m\setminus Q$. Then $sI\subseteq I$ and $sg\in I$, so $sa\in I$ for every $a\in P=\sqrt I$. In particular $IR_Q=PR_Q$. The local ring $(R/I)_Q$ is therefore a localization of the domain $R/P$ and is reduced. The prime $P$ is a point of the punctured spectrum, and its closure there is the whole punctured spectrum because every prime containing $I$ contains $P$. The punctured spectrum is thus nonempty, irreducible and reduced, hence integral.

Finally, the displayed spanning set for $I$ gives $\mu(I)\le 3$. In the formal argument, the span finrank is bounded by the cardinality of this set, which is at most three by counting the generators. Applying the proposed universal bound to the verified hypotheses would give $4\le\mu(I)\le3$, a contradiction.

## Lean statements

- `OMA.S_mo_490031.main` is the proposed universal lower bound. It asserts $d\le\mu(I)$ for every natural number $d$ and every ideal $I$ in the $d$-variable complex formal power series ring satisfying the radical, localization and associated-prime hypotheses above. [Lean statement](statement.lean)
- In `OMA.Mo490031`, `normal_exists`, `normal_unique` and `qm_eq_of_deg_wt` give the monomial reductions and equality of quotient classes for matching degrees and weights. `coeff_param` computes substitution coefficients, `clip_mem_P` handles finite truncations, and `P_eq_ker` identifies the parametrization kernel. [Lean proof](proof.lean)
- In the same namespace, `P_prime` and `P_ne_mmax` establish primality and strict containment in the maximal ideal, using that the ring is local. `g_not_I`, `Xv_mul_g_mem` and `annG_eq_mmax` show that the nonzero class of $g$ has annihilator $\mathfrak m$. `mmax_associated`, `I_radical`, `off_mmax` and `I_spanFinrank` verify the associated-prime, radical, localization and generator claims. [Lean proof](proof.lean)
- `OMA.disproof` negates the type of `OMA.S_mo_490031.main` using the ideal `OMA.Mo490031.I` in dimension four. [Lean proof](proof.lean)
