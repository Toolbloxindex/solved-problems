# The Cartan functional satisfies $-\eta([E,F])=-1$ in $\mathfrak{sl}_2(\mathbb C)$

## Source and exact scope

The source problem asks about a tri-grading on the de Rham complex of a Lie group. The matrix identities proved here give a mixed-degree obstruction for the root and Cartan splitting of $\mathfrak{sl}_2(\mathbb C)$. The formalization was AI-generated with Codex and submitted by @Genbox. [MathOverflow problem, “A tri-grading on the de Rham complex of a Lie group?”](https://mathoverflow.net/questions/376719)

Write $\mathfrak{sl}_2(\mathbb C)$ for the trace-zero complex $2\times2$ matrices, with bracket $[A,B]=AB-BA$. We number rows and columns by $0,1$ and set

$$
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

Every trace-zero complex $2\times2$ matrix has a unique expansion in $E,F,H$, with coefficients given by its upper-right, lower-left, and upper-left entries. These matrices span the positive-root, negative-root, and Cartan lines, respectively. Define the complex linear functional $\eta$ on all complex $2\times2$ matrices by $\eta(A)=(A_{00}-A_{11})/2$. For the restriction of $\eta$ to the Lie algebra, we use the Chevalley–Eilenberg differential with trivial coefficients, so $(d\eta)(X,Y)=-\eta([X,Y])$.

**Theorem.** For the fixed matrices $E,F,H\in M_2(\mathbb C)$ and the functional $\eta\colon M_2(\mathbb C)\to\mathbb C$ defined above, the following seven identities hold simultaneously without hypotheses.

$$
\begin{gathered}
[E,F]=H,\qquad \eta(E)=0,\qquad \eta(F)=0,\qquad \eta(H)=1,\\
-\eta([E,F])=-1,\qquad \eta([H,E])=0,\qquad \eta([H,F])=0.
\end{gathered}
$$

## Proof

For $i,j\in\{0,1\}$, matrix multiplication gives

$$
(AB)_{ij}=A_{i0}B_{0j}+A_{i1}B_{1j}.
$$

The only nonzero entry of $E$ is $E_{01}=1$, and the only nonzero entry of $F$ is $F_{10}=1$. Thus $EF$ has just one nonzero entry, a $1$ in position $(0,0)$, and $FE$ has just one nonzero entry, a $1$ in position $(1,1)$. Their difference is $H$.

Both diagonal entries of $E$ and $F$ vanish, so $\eta(E)=\eta(F)=0$. The diagonal entries of $H$ give $\eta(H)=(1-(-1))/2=1$. Substituting $[E,F]=H$ gives $-\eta([E,F])=-1$.

Left multiplication by $H$ scales rows $0,1$ by $1,-1$, respectively, and right multiplication by $H$ scales columns $0,1$ by the same factors. Hence $HE=E$, $EH=-E$, $HF=-F$, and $FH=F$. In particular, $[H,E]=2E$ and $[H,F]=-2F$, so both brackets have zero diagonal and both have $\eta$-value zero. These commutators with $H$ also give the positive- and negative-root signs for $E$ and $F$.

Lean uses entrywise matrix equality for $[E,F]=H$. It splits the row and column indices over $\{0,1\}$ and machine-checks $(EF)_{ij}-(FE)_{ij}=H_{ij}$ at all four pairs, expanding the sum over the two inner indices and normalizing the resulting complex numeral expressions. For the scalar identities it machine-checks the diagonal difference divided by $2$ on the five inputs $E,F,H,[H,E],[H,F]$, yielding $0,0,1,0,0$, respectively. For the two bracket inputs it expands the products in the diagonal entries using the same two-term sum. The remaining scalar identity follows by rewriting with $[E,F]=H$ and $\eta(H)=1$.

To see the obstruction expressed by these identities, let $E^*,F^*,H^*$ be the dual basis on $\mathfrak{sl}_2(\mathbb C)$. The three evaluations of $\eta$ identify its restriction with $H^*$. The differential is an alternating two-form by the bracket formula. Its values on $(E,F),(E,H),(F,H)$ are $-1,0,0$, so $d\eta=-E^*\wedge F^*$. With degrees ordered as positive-root, negative-root, and Cartan, $\eta$ has degree $(0,0,1)$ and $d\eta$ has degree $(1,1,0)$. A sum of maps each raising one coordinate by one and preserving the other two would send $\eta$ into degrees $(1,0,1)$, $(0,1,1)$, and $(0,0,2)$. The last space is zero since the Cartan line is one-dimensional, and the other two spaces have zero component of degree $(1,1,0)$. This gives the stated obstruction for the grading induced by this splitting.

## Lean statements

- `OMA.S_mo_376719.E`, `OMA.S_mo_376719.F`, and `OMA.S_mo_376719.H` define the three complex matrices. `OMA.S_mo_376719.eta` defines the diagonal functional, and `OMA.S_mo_376719.bracket` defines the matrix commutator.
- `OMA.S_mo_376719.main` states the conjunction of the seven identities. [Lean statement](statement.lean)
- `OMA.solution` proves that same conjunction. [Lean proof](proof.lean)
