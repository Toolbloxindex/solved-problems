# Counterexample for $D_x(2-\cos x-\cos y)D_x+D_xD_z$ on the flat three-torus of period $2\pi$ with trivial square-integrable Fourier deficiency kernels at $\pm i$ and incomplete lifted quadratic Hamiltonian flow

## Source and exact scope

Yves Colin de Verdière and Corentin Le Bihan ask whether a formally self-adjoint differential operator on a closed manifold is essentially self-adjoint exactly when the Hamiltonian flow of its symbol is complete. The counterexample below concerns the quantum-to-classical implication in the flat three-torus formulation, using Fourier deficiency equations and the lifted flow of the quadratic symbol. [Source problem](https://arxiv.org/abs/2004.06937)

Statement credited to @marcusbuffett. The statement comes from the upstream repository at commit `ae27933512517071023c18255fd9dbc80e5a1c98`.

On $(\mathbb R/2\pi\mathbb Z)^3$, set
$$
P=D_x A(x,y)D_x+D_xD_z,\qquad
A(x,y)=2-\cos x-\cos y,\qquad D_j=-i\partial_j.
$$
On smooth periodic functions, periodic integration by parts makes each $D_j$ formally symmetric. The first summand is formally symmetric because $A$ is real, and the second is formally symmetric because $D_x$ and $D_z$ commute. The quadratic Hamiltonian is $H=A(x,y)\xi^2+\xi\zeta$.

The Fourier formulation uses integer frequencies $n$ and $m$ in $x$ and $z$, with $y$ in one open period. Testing the adjoint equation $P^*f=i\varepsilon f$ against an individual Fourier mode times a smooth function of $y$ gives the recurrence below. In these coordinates $D_x$ and $D_z$ multiply by $n$ and $m$, and multiplication by $\cos x$ averages the shifts by $1$ and $-1$ in $n$. The two differentiations in $D_x A D_x$ thus give the neighbor weights $n(n-1)/2$ and $n(n+1)/2$. The period endpoints in $y$ have measure zero. The classical formulation lifts the three position coordinates to $\mathbb R$ and asks for a trajectory defined for all real times.

In this example, a square-integrable family of Fourier coefficients can solve either deficiency equation only by vanishing almost everywhere. The same operator has a local trajectory of its quadratic Hamiltonian whose lift cannot continue through a finite time endpoint.

**Counterexample.** Let $P$ and $H$ be as above, and let $\mu$ be Lebesgue measure restricted to $(0,2\pi)$. The Fourier condition for quantum completeness holds, and the lifted Hamiltonian condition for classical completeness fails.

1. For every $\varepsilon\in\{1,-1\}$ and every family $u(y,m,n)\in\mathbb C$ indexed by $y\in\mathbb R$ and $m,n\in\mathbb Z$, suppose each $y\mapsto u(y,m,n)$ is almost everywhere strongly measurable for $\mu$, the family $\bigl(|u(y,m,n)|^2\bigr)_{(m,n)\in\mathbb Z^2}$ is summable for $\mu$-almost every $y$, and its sum as a function of $y$ is integrable for $\mu$. Suppose also that for $\mu$-almost every $y$ and every $m,n\in\mathbb Z$,
   $$
   \bigl((2-\cos y)n^2+nm-i\varepsilon\bigr)u(y,m,n)
   =\frac{n(n-1)}2u(y,m,n-1)+\frac{n(n+1)}2u(y,m,n+1).
   $$
   Then for $\mu$-almost every $y$ the entire family $u(y,\cdot,\cdot)$ is zero.
2. There are real numbers $a<b$ and a path $p\colon\mathbb R\to\mathbb R^6$ whose components are differentiable on $(a,b)$ and obey
   $$
   x'=2A(x,y)\xi+\zeta,\qquad y'=0,\qquad z'=\xi,
   \qquad \xi'=-\sin x\,\xi^2,\qquad
   \eta'=-\sin y\,\xi^2,\qquad \zeta'=0.
   $$
   No path satisfying these equations at every real time agrees with $p$ in all six coordinates throughout $(a,b)$.

## Proof

### A lifted trajectory with no global extension

For $0<t<2\pi$ we have $\cos t=1-2\sin^2(t/2)<1$, since $0<t/2<\pi$ and sine is positive on $(0,\pi)$. Take $(a,b)=(0,1)$ and put $D(t)=1-\cos t$. On that interval set
$$
x(t)=t,\quad y(t)=0,\quad z(t)=-\frac{\sin t}{D(t)},\quad
\xi(t)=\frac1{D(t)},\quad \eta(t)=0,\quad \zeta(t)=-1.
$$
The path is represented in Lean by functions on all of $\mathbb R$, using division with value zero at a zero denominator. Only the values and derivatives on $(0,1)$ enter the local Hamilton equations. There $D(t)>0$, since $1<2\pi$, and $A(t,0)=D(t)$. Therefore $2A(x,y)\xi+\zeta=1=x'$. The quotient rule and $\sin^2 t+\cos^2 t=1$ give
$$
z'(t)=\frac{-\cos t\,D(t)+\sin^2 t}{D(t)^2}
     =\frac1{D(t)},\qquad
\xi'(t)=-\frac{\sin t}{D(t)^2}.
$$
The remaining three derivatives vanish because $y,\eta,\zeta$ are constant and $\sin y=0$. This verifies every equation on $(0,1)$.

If $q$ were a global extension, its momentum coordinate $q_\xi$ would be continuous by differentiability at each real time. The set on which $D(t)q_\xi(t)=1$ would then be closed and would contain $(0,1)$. It would contain $0$ as well, since $0$ lies in the closure of $(0,1)$. But $D(0)=0$, which gives $0=1$.

### Decay for the weighted recurrence

We first prove the estimate used on the positive Fourier modes. Let $r_k\geq 0$ tend to zero and put $s_k=kr_k$ for integers $k\geq 0$. Suppose there are $d>0$ and an integer $N\geq 0$ such that
$$
(2+d)s_{k+1}\leq s_k+s_{k+2}\qquad(k\geq N).
$$
Since $d s_{k+1}\geq 0$, the first differences $s_{k+1}-s_k$ are nondecreasing for $k\geq N$. If such a difference at some $k\geq N$ were $\delta>0$, summing the subsequent differences would give $s_{k+j}\geq s_k+j\delta\geq j\delta$ for every $j\geq 0$. Choose $j\geq\max(k,1)$ large enough that $r_{k+j}<\delta/2$, using $r_k\to 0$. Then $s_{k+j}<(k+j)\delta/2\leq j\delta$, a contradiction. Hence $s_{k+1}\leq s_k$ on the tail.

Substitution of $s_{k+2}\leq s_{k+1}$ now gives $(1+d)s_{k+1}\leq s_k$. With $\rho=(1+d)^{-1}\in(0,1)$, induction gives $0\leq s_{N+j}\leq s_N\rho^j$. The geometric bound tends to zero, so $s_k\to 0$.

### Vanishing of the Fourier modes

Fix $y$ with $\cos y<1$, $m\in\mathbb Z$, and a real $\varepsilon\ne 0$. Write $u_n$ for a sequence satisfying the deficiency recurrence at every integer $n$. First assume that $\sum_{k\geq 0}|u_k|^2<\infty$. For $k\geq 0$ set $v_k=ku_k$. At each $j\geq 1$, multiplication of the recurrence by $2/j$ gives
$$
(a_j-i b_j)v_j=v_{j-1}+v_{j+1},\qquad
a_j=2(2-\cos y)+\frac{2m}{j},\qquad b_j=\frac{2\varepsilon}{j^2}.
$$
Here $v_0=0$ by definition. Let $d=1-\cos y>0$ and choose a nonnegative integer $N\geq -2m/d$. For $k\geq N$ we have $2m/(k+1)\geq -d$, so $a_{k+1}\geq 2+d$. The modulus of the coefficient $a_{k+1}-i b_{k+1}$ is at least its real part. Taking moduli in the recurrence and using the triangle inequality gives
$$
(2+d)|v_{k+1}|\leq |v_k|+|v_{k+2}|.
$$
The nonnegative terms $|u_k|^2$ of the convergent sum tend to zero, so $r_k=|u_k|\to 0$. Since $|v_k|=kr_k$, the decay estimate shows that $v_k\to 0$.

Multiplying the recurrence at $j$ by $\overline{v_j}$ and taking imaginary parts gives
$$
\operatorname{Im}(\overline{v_j}v_{j+1})
=\operatorname{Im}(\overline{v_{j-1}}v_j)-b_j|v_j|^2.
$$
Indeed, the term from $v_{j-1}$ has the opposite imaginary part to its conjugate $\overline{v_{j-1}}v_j$. Define the real sequence
$$
F_k=-\varepsilon\operatorname{Im}(\overline{v_k}v_{k+1}).
$$
For $j\geq 1$ the identity yields
$$
F_j-F_{j-1}=\varepsilon b_j|v_j|^2
=\frac{2\varepsilon^2}{j^2}|v_j|^2.
$$
Thus $F_k$ is nondecreasing, starts at zero because $v_0=0$, and tends to zero by $v_k\to 0$ and continuity of conjugation, multiplication and imaginary part. Every $F_k$ is between $F_0$ and the limit, so all are zero. Since $2\varepsilon^2/j^2>0$, every $v_j$ with $j\geq 1$ vanishes, and hence so does every $u_j$ with $j\geq 1$.

Now suppose the sequence is square-summable over all of $\mathbb Z$. The sums over the nonnegative and nonpositive indices are finite, by restriction along the injections $k\mapsto k$ and $k\mapsto-k$ from the nonnegative integers. The reflected sequence $\widetilde u_n=u_{-n}$ satisfies the same equation with $m$ replaced by $-m$. In the equation at $-n$, the square of the index stays $n^2$, the product with $m$ becomes $n(-m)$, and the two neighbor terms exchange places, with weights $n(n-1)/2$ and $n(n+1)/2$ in the reflected equation. Applying the positive-mode argument to $\widetilde u$ shows that every negative mode of $u$ vanishes. At $n=0$, the equation is $-i\varepsilon u_0=0$, which forces $u_0=0$.

### Application to the coefficient family

Take $\varepsilon$ and $u$ from the first assertion. Both allowed values of $\varepsilon$ are nonzero. The restricted measure $\mu$ is concentrated on $(0,2\pi)$. Intersect this full-measure set with the sets on which the double summability and all the recurrence equations hold. For each $y$ in the intersection we have $\cos y<1$. For any $m$, the sum $\sum_{n\in\mathbb Z}|u(y,m,n)|^2$ is finite by restricting the double sum to the injective slice $n\mapsto(m,n)$. The sequence argument applies to this slice and gives $u(y,m,n)=0$ for every $n$. It holds for every $m$ at the same $y$, giving the required almost-everywhere vanishing. This proves quantum completeness in the stated sense. Together with the nonextendible trajectory, it falsifies the implication from quantum to classical completeness for these predicates.

## Lean statements

- `OMA.S_arxiv_2004_06937.Path`, `coefficient` and `Integrates` specify the six lifted coordinates, the function $A$, and the six derivative equations. `ClassicalComplete` requires a global solution agreeing with every local solution on its open interval.
- In the same namespace, `transverseMeasure`, `FourierEquation`, `SquareIntegrable` and `QuantumComplete` specify the measure, recurrence, integrability hypotheses and almost-everywhere vanishing assertion. `OMA.S_arxiv_2004_06937.main` is the proposed equivalence of the two completeness predicates. [Lean statement](statement.lean)
- In `OMA.ArXiv200406937`, `cos_lt_one_of_mem_period` gives the strict cosine bound on one open period, and `classical_incomplete` verifies the nonextendible trajectory. `weighted_decay` proves decay of $kr_k$ under the eventual inequality. `divide_recurrence` gives the weighted recurrence at a nonzero index, and `flux_identity` gives the imaginary-part identity.
- In that proof namespace, `positive_modes_zero` proves vanishing of the positive modes for any nonzero real $\varepsilon$, under the strict cosine bound, square summability on the nonnegative indices, and the integer recurrence. `fourier_kernel_zero` extends the result to all integer modes under square summability over $\mathbb Z$. `quantum_complete` applies that result almost everywhere to the two allowed signs. `OMA.disproof` negates the type of `main` by applying its forward implication to `quantum_complete` and contradicting `classical_incomplete`. [Lean proof](proof.lean)

## References

[Source problem](<https://arxiv.org/abs/2004.06937>) — Yves Colin de Verdìère, Corentin Le Bihan  
Formal statement — credited to @marcusbuffett
