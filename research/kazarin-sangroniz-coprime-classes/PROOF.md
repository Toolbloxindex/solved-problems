# The conjugacy-class inequality for coprime factorizations of finite almost-simple groups

## Introduction
In 1999, Lev S. Kazarin and Josu Sangroniz asked whether the class number of a finite group is at most the product of the class numbers of two subgroups of coprime orders whose product is the whole group. The question is Problem 14.44 in the Kourovka Notebook. Gallagher's inequality answers it when one of the factors is normal. Colin Reid proved the inequality for soluble groups of small relative Fitting height and for all soluble groups through order 2,000. The unrestricted question remains open. [Kourovka Notebook, Problem 14.44 and Archive 11.43](https://arxiv.org/pdf/1401.0300v51#page=80) · [Gallagher, pp. 175–179](https://doi.org/10.1007/BF01113339) · [Reid, Theorems A and F](https://arxiv.org/abs/0810.5494v1)

**Theorem 1.** Let $L$ be a finite nonabelian simple group, and let $L\le G\le\operatorname{Aut}(L)$. Let $A,B\le G$ satisfy $G=AB$ and $\gcd(|A|,|B|)=1$. If $k(X)$ denotes the number of conjugacy classes of a finite group $X$, then
$$
k(G)\le k(A)k(B).
$$

Feng, Li, Li, Wang, Xia and Zou classify the exact factorizations of almost-simple groups. We use their classification to establish the class-number inequality throughout this class. Their theorem reduces the proof to alternating, projective linear and symplectic families and a finite table. In the projective linear family of dimension at least three, coprimality forces a point stabilizer and a cyclic factor in the simple socle. Class-number bounds then absorb the field automorphisms. In dimension two the orders and class numbers of the rank-one tori and point stabilizers suffice. [Feng, Li, Li, Wang, Xia and Zou, Theorem 1.2](https://arxiv.org/abs/2407.12416v2)

## Preliminary bounds

For $J\le X$ and $t=[X:J]$, we use
$$
k(J)/t\le k(X)\le t\,k(J).
$$
Each $X$-class meets $J$ in at most $t$ classes of $J$. Indeed, $J$ acts by conjugation on the entire $X$-class and has at most $t$ orbits there. For the upper bound, each irreducible character of $X$ occurs in the induction of at least one irreducible character $\theta$ of $J$. Each such constituent has degree at least $\theta(1)$, by Frobenius reciprocity. Hence $\theta$ accounts for at most $t$ distinct constituents. These bounds are also recorded by Fulman and Guralnick. [Fulman and Guralnick, Lemma 2.1](https://doi.org/10.1090/S0002-9947-2012-05427-4)

In particular, the theorem holds if one factor is abelian, since its class number is its order and that order is the index of the other factor. Suppose a factor, say $A$, contains $L$. The image of $B$ embeds in $\operatorname{Out}(L)$ and has order prime to $|L|$. The Hall subgroup of $\operatorname{Out}(L)$ for primes outside $|L|$ is central and cyclic by Malle and Navarro, so $B$ is cyclic. Every nontrivial normal subgroup of $G$ contains $L$, since a normal subgroup intersecting $L$ trivially centralizes $L$ and $C_{\operatorname{Aut}(L)}(L)=1$. Thus the remaining factors are core-free. [Malle and Navarro, Proposition 3.2](https://doi.org/10.4171/DM/355)

For any $N\unlhd G$, put $A_N=A\cap N,\ B_N=B\cap N$. The images of $A,B$ in $G/N$ have coprime orders and multiply to $G/N$. Comparing orders gives $N=A_NB_N$. Writing $u=[G:N]$, the two class-number bounds yield
$$
k(G)\le u\,k(N),\qquad k(A)k(B)\ge k(A_N)k(B_N)/u .
\tag{1}\label{eq:index}
$$
Apply the exact-factorization classification to the remaining core-free factors. We use its cases (a)–(f) with $A,B$ interchanged if needed. [Feng, Li, Li, Wang, Xia and Zou, Theorem 1.2](https://arxiv.org/abs/2407.12416v2)

## Alternating and symplectic socles

In case (a), $L=A_n$ and $B$ is $A_{n-1}$ or $S_{n-1}$. For $n\ne 6$, $\operatorname{Aut}(A_n)=S_n$, and $|A|$ is $n$ or $2n$: $S_{n-1}$ could have index $n/2$ in $A_n$ only if it embedded there, and an index smaller than $n$ in the simple group $A_n$ is impossible by the coset action and $n!/2>(n-1)!$. Since $B$ is even, $|A|=n$ is odd. If $n$ were composite, a prime divisor of $n$ would also divide $(n-1)!/2$. Thus $A$ is cyclic of prime order. For $n=6$, $|G|=360u$ with $u\mid 4$ and $|B|=60$ or $120$. The index is even except when $u=1$ and $|B|=120$, which would give an impossible index three in $A_6$. [Atlas of Finite Group Representations, $A_6$](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A6/)

In case (b), $A$ is transitive on the unordered pairs of an $n$-point set, where $n$ is a prime power, and $A_{n-2}\le B\le S_{n-2}\times S_2$. The order of $A$ is divisible by $\binom n2$. If $n$ is odd and $n\ge 7$, a prime divisor of $(n-1)/2$ divides $|B|$. If $n$ is even and $n\ge 8$, then $n$ is a power of two and both factors are even. For $n=5$, $|A|$ divides $|\operatorname{A\Gamma L}_1(5)|=20$ and is divisible by $10$. For $G=A_5$, the choice $|A|=20$ would give an impossible index three, and $|A|=10$ shares the prime two with $|B|=6$. For $G=S_5$, the possible orders $10,20$ give even indices as well.

In case (c), $n=q+1$ and the factors contain $\operatorname{PSL}_2(q)$ and $A_{q-2}$, respectively. If $q\ge7$, both have even order. For $q=5$ they share the prime three. For $q=4$, the factor containing $\operatorname{PSL}_2(4)\cong A_5$ contains the socle, since $A_5$ is the unique index-two subgroup of $S_5$.

In case (e), $L=\operatorname{Sp}_{2m}(q)$ with $q$ even and $m\ge3$ odd. The intersection $B_L$ is $\Omega^-_{2m}(q)$, of order divisible by $q^{m(m-1)}$ and of index $q^m(q^m-1)$ in $L$. Both $|B_L|$ and $|A_L|=[L:B_L]$ are even. [Burness and Li, Theorem 3(iv) and Table 5](https://arxiv.org/abs/1910.00644v2)

## Projective linear socles

In case (d), $L=\operatorname{PSL}_n(q)$, where $q=p^f$. Write $d=\gcd(n,q-1)$ and $R=(q^n-1)/(q-1)$. The classification puts $A_L$ in the normalizer of the cyclic Singer subgroup of order $R/d$, with quotient of order dividing $n$, and gives a normal subgroup $V:\operatorname{SL}_{n-1}(q)$ in $B_L$. Here $V$ is the unipotent radical of a line or hyperplane parabolic $P$, of order $q^{n-1}$. This normal subgroup has $V$ as its largest normal $p$-subgroup. For $n-1\ge2$, the natural module of $\operatorname{SL}_{n-1}(q)$ is irreducible, and a normal $p$-subgroup would have nonzero fixed space on that module and hence act trivially. For $n-1=1$ the quotient is trivial. The normalizer of $V$ in $L$ is $P$, since $V$ determines the line or hyperplane. Therefore $B_L\le P$, and $[P:V\rtimes\operatorname{SL}_{n-1}(q)]=(q-1)/d$, by the block-matrix description of $P$. [Feng, Li, Li, Wang, Xia and Zou, Theorem 1.2(d)](https://arxiv.org/abs/2407.12416v2) · [Burness and Li, Theorem 3(iii)](https://arxiv.org/abs/1910.00644v2)

Put $s=[P:B_L]$. We have $|A_L|=Rs$, so $s$ divides $n/d$ and $(q-1)/d$. These integers are coprime. Consequently $B_L=P$ and $|A_L|=R$.

Suppose first that $n\ge3$. A prime $r\mid d$ would divide $R$, since $q\equiv1\bmod r$ and $r\mid n$. It would also divide $|P|=q^{n-1}|\operatorname{GL}_{n-1}(q)|/d$, since the numerator contains $(q-1)^{n-1}$ as a divisor and $d\mid q-1$. The factors have coprime orders, so $d=1$. Now $\gcd(R,n)=1$. In fact if $r\mid R,n$ is prime and $r<n$, then $r\nmid q$ and the multiplicative order of $q\bmod r$ is at most $r-1\le n-2$. Thus $r$ divides $|\operatorname{GL}_{n-1}(q)|$, a contradiction. If $r=n$ is prime, that order divides both $n$ and $n-1$, so $r\mid q-1$, contrary to $d=1$. It follows that $A_L$ lies in the cyclic Singer subgroup and is cyclic of order $R$.

Since $B$ normalizes $P$, it has trivial image under the graph-automorphism quotient of order two. The transpose-inverse graph automorphism interchanges line and hyperplane stabilizers, which are nonconjugate in $L$ for $n\ge3$. A line stabilizer fixes a line, whereas a hyperplane stabilizer fixes none. Field automorphisms preserve both types. The subgroup $A$ is odd because $P$ is even, so $A$ also has trivial graph image. With $d=1$, the remaining outer automorphisms are field automorphisms. In particular $u=[G:L]\le f$. [Malle and Navarro, proof of Proposition 3.2, and the automorphism description cited there](https://doi.org/10.4171/DM/355)

The quotient $P/V$ is $\operatorname{GL}_{n-1}(q)$. Companion matrices give at least $q^{n-2}(q-1)$ classes there, one per monic polynomial of degree $n-1$ with nonzero constant term. Also $k(L)\le(5/2)q^{n-1}$. Since $R\ge q^{n-1}$, (1) gives the claimed inequality as soon as $q^{n-2}(q-1)\ge(5/2)f^2$. If $f\ge2$, this follows from $2^f\ge 2f$ and $2f(2f-1)\ge(5/2)f^2$. For $f=1$ it holds when $q\ge3$ or $n\ge4$. In the remaining case $n=3,\ q=2$, we have $u=1$ and $A=A_L$ is cyclic. [Fulman and Guralnick, Proposition 3.6(1)](https://doi.org/10.1090/S0002-9947-2012-05427-4)

For $n=2$, the same order argument gives $B_L=P$, a Borel subgroup of order $q(q-1)/d$, and $|A_L|=q+1$. In even characteristic $A_L$ is a cyclic torus, and in odd characteristic it is the full dihedral torus normalizer. For odd $q$, coprimality forces $q\equiv3\bmod 4$. The class counts in dimension two are
$$
k(\operatorname{PSL}_2(q))=
\begin{cases}q+1 & (q\text{ even}),\\ (q+5)/2 &(q\text{ odd}),\end{cases}
\qquad k(\operatorname{PGL}_2(q))=q+2\quad(q\text{ odd}).
$$
These counts follow from the identity, the nonidentity unipotents (one class in $\operatorname{PGL}_2(q)$, two in $\operatorname{PSL}_2(q)$ for odd $q$, and one for even $q$) and the nonidentity elements in each of the split and nonsplit cyclic tori modulo inversion. For the unipotents use the upper triangular form with an off-diagonal entry in $\mathbb F_q^\times$. In odd characteristic its two square classes distinguish the special linear conjugacy classes. For semisimple elements, the unordered eigenlines give the split and nonsplit cases, and exchanging them inverts the element. In the special linear group the semisimple conjugacies can be adjusted to determinant one by the centralizer in $\operatorname{GL}_2(q)$, whose determinants are all of $\mathbb F_q^\times$. The torus orders in the special projective group are $(q-1)/d,(q+1)/d$, and in the full projective group they are $q-1,q+1$. The Borel class number is $d+(q-1)/d$, since its cyclic quotient acts freely on nonzero vectors in the additive kernel. A dihedral group of order $2m$ with $m$ even has $m/2+3$ classes, from inversion orbits of rotations and the two reflection classes.

For even $q=2^f$ we have $u\mid f$. From (1) and the quotient of the Borel, $q-1\ge f^2$ suffices, which holds for $f\ge5$ by induction. For $f=2,4$, the outer index is a power of two, so all of it lies on the Borel side and $A=A_L$ is cyclic. When $u=1$, the torus is itself a factor and the abelian-factor bound applies. For $f=3,u=3$, the order of $A$ is $27$, since the torus has order nine, and $B=P$ has at least seven classes. A group of order $27$ has at least $11$ classes: the abelian case is immediate, and in the nonabelian case the center has order three and every noncentral class has size at most three. Hence $k(A)k(B)\ge77>27\ge k(G)$.

For odd $q\equiv3\bmod4$, $f$ is odd and $p\equiv3\bmod4$. If $u$ is odd then $u\mid f$. The two socle factors have class numbers $(q+13)/4$ and $(q+3)/2$. By (1) it is enough that
$$
(q+13)(q+3)\ge4f^2(q+5).
$$
For $f=1$ this holds for $q\ge7$. For $f=3$ it holds for $q\ge27$, since the ratio on the left divided by $q+5$ is $q+11-16/(q+5)$. For $f\ge5$, $q\ge3^f\ge4f^2$.

If $u$ is even, $G$ contains $G_0=\operatorname{PGL}_2(q)$. Indeed the outer diagonal involution is the unique involution in the product of the diagonal and field groups, of orders two and $f$. The factor in $G_0$ on the Borel side is $B_L=P$. The other factor has even order, so the Borel side has odd order and does not gain the index two. On the other side $A\cap G_0$ has order $2(q+1)$ and normalizes the cyclic rotation subgroup of $A_L$, which is characteristic in $A_L$ for $q\ge7$. In $G_0$ its normalizer is the dihedral normalizer of the nonsplit torus. This follows by stabilizing the unordered pair of eigenlines over the quadratic field: the pointwise stabilizer of that pair is the cyclic torus and the field involution exchanges the two eigenlines. Thus $k(A\cap G_0)=(q+7)/2$. By (1) for $G_0$, it suffices that
$$
(q+7)(q+3)\ge4 f^2(q+2).
$$
The ratio of the left side to $q+2$ is $q+8+5/(q+2)$. The only possible exception is $q=27$, $f=3$, since for $f\ge5$ we have $q\ge4 f^2$, and when $f=3$ the next allowed field after $27$ has size at least $343$. At $q=27$ the case $[G:G_0]=1$ follows directly from (1). When $[G:G_0]=3$, the prime three is on the Borel side, so $k(A)=17$ and $B$ has a quotient of order $39$ by its unipotent subgroup $V$ of order $27$. Since $V=O_3(B_L)$, it is characteristic in $B_L$ and normal in $B$. A group of order $39$ is cyclic or has shape $13:3$, and in either case has at least seven classes. Thus $k(A)k(B)\ge119>3(27+2)\ge k(G)$.

## The finite cases

Case (f) refers to two tables. In the nonsolvable-factor table all rows in the reference have both factors even. In Burness and Li's Table 4, precisely rows 12–16, 23, 36–37 and 42–43 allow coprime orders. The complementary rows have a common prime $2$ or $3$, as listed in the verification appendix. In rows 12, 36 and 42 a factor is cyclic. [Li, Wang and Xia, Table 1.1, rows 4–23](https://arxiv.org/abs/2012.09551v6) · [Burness and Li, Table 4](https://arxiv.org/abs/1910.00644v2)

| Row | Upper bound on $k(G)$ | Lower bound on $k(A)k(B)$ |
| --- | ---: | ---: |
| 13 | $16$ | $7\cdot3=21$ |
| 14 | $14$ | $13\cdot5=65$ |
| 15 | $17$ | $11\cdot5=55$ |
| 16 | $32$ | $31\cdot5=155$ |
| 23 | $40$ | $11\cdot18=198$ |
| 37 | $10$ | $7\cdot2=14$ |
| 43 | $17$ | $13\cdot2=26$ |

In rows 13–16, use the projective rank-two class counts above and (1) in row 13. The allowed Frobenius factors $p:r$ have $r+(p-1)/r$ classes. The other factor is $A_4$, an order-two extension of $A_4$, $S_4$ or $A_5$. An order-two extension of $A_4$ has a quotient of order six by the characteristic Klein subgroup of $A_4$, hence at least three classes. The class numbers of $S_4$ and $A_5$ are five by cycle type, with the five-cycle type splitting in $A_5$. In row 23, $G=\operatorname{PSL}_5(2)$, so Fulman and Guralnick give $k(G)\le40$, and the even factor surjects onto $S_3\times\operatorname{PSL}_3(2)$, of class number $3\cdot6$. The group $\operatorname{PSL}_3(2)\cong\operatorname{PSL}_2(7)$ has six classes by the rank-two count. In rows 37 and 43 the Atlas gives $k(M_{11})=10$ and $k(M_{23})=17$. The even factors are nontrivial, so each has at least two classes.  [Atlas, $M_{11}$ classes](https://brauer.maths.qmul.ac.uk/Atlas/v3/group/M11) · [Atlas, $M_{23}$ classes](https://brauer.maths.qmul.ac.uk/Atlas/v3/group/M23)

## Verification

The excluded rows of Burness and Li's Table 4 have a common prime in the two factor orders.

| Common prime | Rows |
| --- | --- |
| $2$ | 1–11, 18, 20–22, 32–35, 38–41, 44–47 |
| $3$ | 17, 19, 24–31 |

Row 12 requires the order-11 option. In rows 13, 14, 16 and 23 the order-two extension on the Frobenius side shares the prime two with the other factor. Row 13 allows the extension of $A_4$ on the even side. These checks use the orders in the table.

GAP 4.15.1 generated the two semilinear factorizations as permutation groups on the projective line and computed conjugacy classes in them. At field sizes 8 and 27, the respective triples of class numbers for the group and its two factors are $(11,11,8)$ and $(23,17,13)$. A separate Python computation independently reproduced both triples. Three benchmark class triples, $(5,5,3)$ for $S_4$, $(5,4,5)$ for $A_5$ and $(6,5,7)$ for $\operatorname{PSL}_2(7)$, also follow by directly enumerating commuting pairs. GAP checks the two Mathieu class numbers against the published class tables. The exploratory computations ran on an Ubuntu amd64 host with twelve logical processors. The original process timings were 8.15 seconds for the permutation examples and symplectic order checks and 4.35 seconds for the semilinear checks and two additional exploratory examples. The replay archive includes the exact inputs, output logs, SHA-256 manifest and commands in `REPLAY.md`. The proof uses the published classification and the class-number arguments in the paper.

Written proof with independent AI mathematical review and finite computational cross-checks. Human specialist review is pending. The theorem has no Lean formalization.

OpenAI Codex developed the proof, searched the literature and prepared the computation code and exposition. Gemini 4 Neon independently reviewed the proof and recomputed selected cases in Python. A separate Codex session prepared the preprint and website summary.
