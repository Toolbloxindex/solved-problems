# Positivity of $q(v)+q(Jv)$ under a zero-set intersection condition

## Source and exact scope

The MathOverflow problem asks why a function $\rho$ that is nonnegative near a totally real submanifold $S$ of a compact almost complex manifold $(X,J)$, vanishes on $S$, and is nondegenerate in the transverse directions must be strictly $J$-plurisubharmonic on some neighborhood of $S$. The problem uses $d^J\rho=-d\rho\circ J$ and defines strict $J$-plurisubharmonicity by $(dd^J\rho)(v,Jv)>0$ for every nonzero tangent vector $v$ at each point of the neighborhood. The catalogue credits Hang for the problem. [MathOverflow problem](https://mathoverflow.net/questions/318757)

The statement submitted by @Genbox in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` gives a supporting result about a single real vector space. Suppose a nonnegative function has a subspace as its zero set and a linear map from the space to itself sends every nonzero vector of that subspace outside it. Then the function values at any nonzero vector and its image have positive sum.

In the geometric setting, at a point $p\in S$ take $E=T_pX$, $L=T_pS$, $J=J_p$, and $q(v)=\operatorname{Hess}_p(\rho)(v,v)$. The local minimum at $p$ makes the Hessian positive semidefinite. The differential vanishes along $S$, so differentiating it in tangent directions shows that the Hessian vanishes when one argument lies in $L$. Transverse nondegeneracy gives a nondegenerate form on $E/L$. This form is positive definite by positive semidefiniteness, so $q$ vanishes exactly on $L$. If $v$ and $Jv$ both lie in $L$, then $Jv\in L\cap J(L)=\{0\}$ by total reality, and $J^2=-\operatorname{Id}$ gives $v=0$. In this application, the criterion gives positivity of the Hessian sum at $p$ for every nonzero tangent vector. The neighborhood conclusion also uses the identity relating this sum to $(dd^J\rho)(v,Jv)$ along $S$ and the extension of positivity to a neighborhood.

**Theorem.** Let $E$ be a real vector space, $J\colon E\to E$ a real-linear map, $L\subseteq E$ a real linear subspace, and $q\colon E\to\mathbb R$ a function. Assume the following conditions hold for every $w\in E$.

- $q(w)\ge 0$.
- $q(w)=0$ if and only if $w\in L$.
- If $w\in L$ and $Jw\in L$, then $w=0$.

Then every $v\in E$ with $v\ne 0$ satisfies

$$
q(v)+q(Jv)>0.
$$

## Proof

Fix $v\ne 0$ and suppose that $q(v)+q(Jv)\le 0$. Nonnegativity applied to $v$ and $Jv$ gives $q(v)+q(Jv)\ge 0$. Thus the sum is zero by antisymmetry of the real order.

Two nonnegative real numbers with sum zero must both vanish. Indeed, if $a+b=0$ and both are nonnegative, then $a=-b\le 0$, so $a=0$ and hence $b=0$. Lean uses this implication from `add_eq_zero_iff_of_nonneg` to obtain $q(v)=q(Jv)=0$.

The zero-set hypothesis now puts both $v$ and $Jv$ in $L$. The third hypothesis forces $v=0$, contradicting the choice of $v$. Since the sum cannot be at most zero, it is strictly positive by the linear order on $\mathbb R$.

## Lean statements

- `OMA.S_mo_318757.main` states the positivity criterion. [Lean statement](statement.lean)
- `OMA.solution` proves the proposition stated by `OMA.S_mo_318757.main`. The Lean proof credits @Toolbloxindex. [Lean proof](proof.lean)
