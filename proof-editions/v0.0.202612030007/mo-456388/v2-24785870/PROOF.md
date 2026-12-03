# The multiplier pairings tend to zero under the dual Dunford–Pettis property

## Source and exact scope

[Alexander Dobrick's MathOverflow problem (2023)](https://mathoverflow.net/questions/456388) asks whether the Dunford–Pettis property of $A^*$ forces the pairing of a weakly null sequence in $A^*$ and a weak-* null sequence in $M(A)$ to tend to zero. The formal theorem uses complex $C^*$-algebras, with units optional. Here $M(A)\subseteq A^{**}$ consists of elements $x$ for which $ax$ and $xa$ are canonically represented in $A$ for every $a\in A$. These products are defined by applying $x$ to functionals precomposed with left and right multiplication by $a$. The weak-* topology on multipliers is inherited from $\sigma(A^{**},A^*)$.

**Theorem.** Suppose $A$ is a complex $C^*$-algebra and $A^*$ has the sequential Dunford–Pettis property: if $y_n\in A^*$ and $u_n\in A^{**}$ are both weakly null in their respective Banach spaces, then $u_n(y_n)\to0$. If $y_n\in A^*$ is weakly null and $x_n\in M(A)$ tends to zero pointwise on $A^*$, then $x_n(y_n)\to0$.

## Proof

If $a_n$ is weakly null in $A$, its canonical image is weakly null in $A^{**}$ because every continuous linear functional on $A^{**}$ restricts to a continuous linear functional on $A$. Thus the hypothesis gives $y_n(a_n)\to0$ for every such sequence. Uniform boundedness applied on the Banach space $A^*$ also gives $M\ge1$ with $\|x_n\|\le M$ for all $n$.

For a fixed $e\in A$, define $R_e(a)=(1-e)a(1-e)$ in the unitization. The functional of $f\in A^*$ given by $x_n(f)-x_n(f\circ R_e)$ is represented by $ex_n+x_ne-ex_ne\in A$, by expanding $1-R_e$ and using the multiplier property. Its evaluations tend to zero against every fixed $f$, because both terms evaluate $x_n$ at fixed functionals. Hence these representatives form a weakly null sequence in $A$. It follows that
$$
x_n(y_n)-x_n(y_n\circ R_e)\longrightarrow0
$$
for each fixed $e$.

Suppose $|x_n(y_n)|\ge\varepsilon>0$ for arbitrarily large $n$. Put $\delta=\varepsilon/(8M)$. Start with $e_0=0$. Given a positive $e_j$ of norm less than one, choose $n_j\ge j$ large enough that $|x_{n_j}(y_{n_j})|\ge\varepsilon$ and the fixed-$e_j$ difference above has norm less than $\varepsilon/2$. Then $g=y_{n_j}\circ R_{e_j}$ satisfies $|x_{n_j}(g)|>\varepsilon/2$, so $\|g\|>4\delta$. Every contraction in a complex $C^*$-algebra is a linear combination of four positive contractions with coefficients $1,-1,i,-i$, by taking real and imaginary self-adjoint parts and then their positive and negative parts. If $|g|$ were at most $\delta$ on every positive contraction, the decomposition would give $\|g\|\le4\delta$. Thus choose a positive contraction $z_j$ with $|g(z_j)|>\delta$.

Choose $e_{j+1}=t\ge e_j$ in the approximate unit of positive contractions of norm less than one. The filter of these contractions with the order of the positive cone is an approximate unit, so $t$ can be taken with $tz_j$ as close as desired to $z_j$ and $(z_j-e_jz_j)t$ as close as desired to $z_j-e_jz_j$. Writing $e=e_j$, $z=z_j$, one has
$$
(t-e)z(t-e)-R_e(z)=(tz-z)(t-e)+(z-ez)t-(z-ez).
$$
Since $\|t-e\|\le2$, we can make the norm of the left side less than $\delta/[2(\|y_{n_j}\|+1)]$. Thus if $c_j=e_{j+1}-e_j$ and $b_j=c_jz_jc_j$, the error in the pairing with $y_{n_j}$ is at most $\delta/2$, giving $|y_{n_j}(b_j)|>\delta/2$.

In the unitization, $0\le c_j\le1$ and $0\le z_j\le1$, so $0\le b_j\le c_j^2\le c_j$. Every finite sum of $c_j$ is at most one by positivity and telescoping over a larger initial interval. Thus every finite subset sum of $b_j$ has norm at most one. For each fixed $f\in A^*$, the corresponding scalar subset sums of $f(b_j)$ are bounded by $\|f\|$. If infinitely many real parts were at least some $\eta>0$, a large finite sum of those real parts would exceed the bound. Applying the same argument to negative real parts and to both signs of imaginary parts gives $f(b_j)\to0$. So $b_j$ is weakly null. Since $n_j\ge j$, $y_{n_j}$ is also weakly null. The Dunford–Pettis consequence gives $y_{n_j}(b_j)\to0$, a contradiction.

## Lean statements

`OMA.S_mo_456388.main` states the pairing limit in the bidual model of the multiplier algebra. `oma_dp_cut` proves the fixed-cutoff estimate, `oma_cutoff_approx` gives the approximation by an increased cutoff, and `oma_cutoff_weak_null` proves weak convergence of the localized elements. `OMA.solution` applies these to the two given sequences. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-456388/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-456388/proof.lean)
