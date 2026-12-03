# The standard $\mathfrak{sl}_2$ triple spans the traceless complex $2\times2$ matrices

## Source and exact scope

In the MathOverflow problem, richrow asks what additional information is needed to recover an action of a complex simple Lie algebra on a vector space from the actions of an $\mathfrak{sl}_2$ triple. The problem suggests assuming the three elements are regular and asks in particular about $\mathfrak{sl}_n$. [MathOverflow problem](https://mathoverflow.net/questions/401288)

The statement submitted by @Genbox is from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. The three fixed matrices below obey the $\mathfrak{sl}_2$ commutator relations. With rows and columns numbered $0$ and $1$, every traceless complex $2\times2$ matrix can be recovered by taking its upper-right, lower-left, and upper-left entries as the coefficients of $E$, $F$, and $H$, respectively.

This is a supporting result for the reconstruction problem. For an action of $\mathfrak{sl}_2(\mathbb C)$, linearity lets one use the same three coefficients to combine the known operators for $E$, $F$, and $H$. The actions of this fixed standard triple therefore suffice to determine the action on $\mathfrak{sl}_2(\mathbb C)$.

**Theorem.** Let
$$
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$
Then $[E,F]=H$, $[H,E]=2E$, and $[H,F]=-2F$, where the bracket is $[X,Y]=XY-YX$. For every $A=(a_{ij})_{i,j\in\{0,1\}}\in M_2(\mathbb C)$ with $\operatorname{tr}(A)=0$,
$$
A=a_{01}E+a_{10}F+a_{00}H.
$$

## Proof

For each row and column pair $(i,j)\in\{0,1\}^2$, the product entry $(XY)_{ij}$ is $X_{i0}Y_{0j}+X_{i1}Y_{1j}$. Substituting the entries of the three matrices gives
$$
EF=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
FE=\begin{pmatrix}0&0\\0&1\end{pmatrix},\qquad
HE=E,\quad EH=-E,\quad HF=-F,\quad FH=F.
$$
Subtracting in the order $EF-FE$, $HE-EH$, and $HF-FH$ gives $H$, $2E$, and $-2F$. In Lean, matrix extensionality reduces each of these three identities to equality of entries at the four index pairs in $\{0,1\}^2$. Expansion of matrix multiplication and normalization of the complex scalar arithmetic verify all twelve equalities.

For a traceless matrix $A$, expanding the trace gives $a_{00}+a_{11}=0$, so $a_{11}=-a_{00}$. Addition and scalar multiplication act entry by entry, giving
$$
a_{01}E+a_{10}F+a_{00}H
=\begin{pmatrix}a_{00}&a_{01}\\a_{10}&-a_{00}\end{pmatrix}
=\begin{pmatrix}a_{00}&a_{01}\\a_{10}&a_{11}\end{pmatrix}
=A.
$$
Lean obtains the diagonal relation by a linear combination of the trace equation. With the entries of $A$ left symbolic, it uses that relation to verify equality between $A$ and the proposed sum at each of $(0,0)$, $(0,1)$, $(1,0)$, and $(1,1)$.

## Lean statements

- `OMA.S_mo_401288.E`, `OMA.S_mo_401288.F`, and `OMA.S_mo_401288.H` define the three displayed complex matrices.
- `OMA.S_mo_401288.main` states the three commutator identities and the entrywise formula for every traceless complex $2\times2$ matrix. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction. [Lean proof](proof.lean)
