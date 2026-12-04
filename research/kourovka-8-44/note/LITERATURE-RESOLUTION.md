# Kourovka Notebook 8.44 and the Mennicke groups

## The question

J. Mennicke, Kourovka Notebook 8.44 (eighth issue, 1982 and December 2026 edition, p. 29) [1].

> Prove or disprove that for all, but finitely many, primes $p$ the group
>
> $$G_p=\langle a,b\mid a^2=b^p=(ab)^3=(b^r a b^{-2r}a)^2=1\rangle,$$
>
> where $r^2+1\equiv0\pmod p$, is infinite.

The entry mentions topological applications and records computer-checked finiteness through $17$. The congruence restricts the question to $p=2$ and primes $p\equiv1\pmod4$. Changing $r$ by a multiple of $p$ leaves the relators unchanged modulo $b^p=1$. The change $b\mapsto b^{-1}$ exchanges the two roots at odd $p$, since $ab^{-1}$ is conjugate by $a$ to $(ab)^{-1}$.

**Theorem** (classification from [2–3]). Among the admissible primes, $G_p$ is finite exactly for $p=2,5,13,17$. Thus the answer to Mennicke's question is affirmative.

## From the presentation to the tessellation

For odd admissible $p$, put $R=\mathbb Z[i]$, $I=(p,r+i)$ and $L=\mathrm{PSL}_2(R)$. Evaluation at $i=-r$ modulo $p$ has kernel $I$, so $R/I\cong\mathbb F_p$. As $R$ is Euclidean, write $I=(z)$ with norm $p$. Grunewald, Helling and Mennicke [2, §1, (13)–(17) and §5, Theorem 2, (69)–(70)] identify $G_p$ with $L/Q_I$, where $Q_I$ is the normal closure in $L$ of the lower unipotents with entries in $I$. In their presentation $A=b$ and $B=a$. Their $AB=ba$ is conjugate to $ab$, and their last relator is $(A^r B A^{-2r} B)^2$.

Let $T_x$ denote the upper unipotent with entry $x$, and put $P=\mathrm{PGL}_2(R)$. Inversion conjugates the lower translations in $L$ to the upper translations $T_x$, $x\in I$. The determinant modulo square units makes $L$ an index-two subgroup of $P$. The complementary coset is represented by $D=[\operatorname{diag}(i,1)]$. Conjugation by $D$ takes $T_x$ to $T_{ix}$ and preserves $Q_I$. The normal closure of $T_z$ in $P$ contains $T_{iz}$ and all products $T_{(m+ni)z}$ for $m,n\in\mathbb Z$. Consequently it equals $Q_I$.

By Görner [3, Definition 2.2, §4 and Lemma 5.2], this normal closure defines the universal octahedral tessellation $\mathcal U_z^{\{3,4,4\}}=\mathbb H^3/Q_I$. It covers the finite-volume base orbifold $\mathbb H^3/P$ with index $[P:Q_I]=2[L:Q_I]$. Volume scales by this index, so the tessellation has finite volume exactly when $G_p$ is finite.

## Which results settle the cases

- **$p=2$.** The fourth relation follows from $a^2=b^2=1$, leaving the dihedral presentation of $S_3$.
- **$p=5,13,17$.** Görner [3, Theorem 2.4 and Table 1, octahedral column] gives finite volume at $z=2+i,3+2i,4+i$, respectively. Baker, Goerner and Reid [4, Theorem 1.1 and §2.2] identify the corresponding principal congruence manifolds as link complements. Meridians are level peripherals and normally generate the link groups, giving $Q_I=\Gamma(I)$, the principal congruence subgroup of $L$. Reduction onto $\mathrm{PSL}_2(\mathbb F_p)$ is surjective by the elementary upper and lower unipotents. The orders are therefore $60$, $1092$ and $2448$.
- **$p=29$.** The conjugate levels are $z=5\pm2i$, since $(29,12+i)=(5-2i)$. In [3, Table 3], the associated congruence manifold at $5+2i$ has $210$ cusps and rational first Betti number $238$. Lemmas 9.6–9.7 give infinite volume. Baker, Goerner and Reid [5, §2 and Table 3, p. 33] explicitly give $|B((5+2i))|=\infty$ by their Magma routine `LowerBound1` (Table 1). Here $B(I)$ is $L$ modulo the normal closure of the level cusp group. The Gaussian base has one cusp, and the level cusp group at odd split prime level consists of the translations $T_x$ with $x\in I$: its nontrivial diagonal unit class fails to reduce to a scalar. Thus $B(I)=L/Q_I$. The reported $12{,}180$ is the order of the finite reduction image. Baker and Reid [6, §2.5 and p. 1090] also report M. H. Şengün’s computation of nonzero cuspidal cohomology at this level. A nonzero rational character vanishing on all peripherals descends to $\Gamma(I)/Q_I$, which also implies infinitude.
- **$p\ge37$ admissible.** Choose $z=x+yi$ with $x\ge y\ge0$ using units and conjugation [3, Definition 2.3]. If $x\le5$ and $x+y\le8$, then $x^2+y^2\le34$. Hence $p\ge37$ forces $x\ge6$ or $x+y\ge9$, so Görner [3, Theorem 8.2] gives infinite volume.

These cases exhaust the admissible primes. The December 2026 Notebook still lists 8.44 without a solution mark. The remaining step is editorial recognition of the published resolution.

## Independent confirmation at $29$

Baker, Goerner and Reid’s infinite-order entry [5, Table 3] was independently confirmed at $r=12$. The replay uses two monomial matrices over $\mathbb Z[t,t^{-1}]$ on $812$ basis rows. The checker verifies the four defining relators at every row. The word `BBabbbbaBAbbABB`, with capitals denoting inverses, sends $e_0$ to $te_0$. Its powers thus have distinct images. A separate exact computation from a freshly constructed degree-$812$ action gives rational first Betti number two for a point stabilizer. The certificate and standard-library Python checker accompany the note.
