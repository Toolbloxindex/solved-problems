# A finite limit and scaled error for eventually differentiable real functions with $t^\nu f'(t)\to a$ at $+\infty$ and $\nu>1$

## Source and exact scope

Mark Haskins, Rowan Juneman and Johannes Nordström pose two existence questions in their 2025 preprint *Sp(2)-invariant expanders and shrinkers in Laplacian flow*. The problem asks for a one-parameter family of complete $\mathrm{SU}(3)$-invariant expanders on the anti-self-dual bundle of $\mathbb{CP}^2$ with the faster-than-Euclidean volume growth described in the paper. It also asks for complete asymptotically conical $\mathrm{SU}(3)$-invariant expanders whose asymptotic cone matches that of the explicit asymptotically conical $\mathrm{SU}(3)$-invariant shrinker referenced there. [Source problem](https://arxiv.org/abs/2501.05437)

The Lean statement at repository commit `ae27933512517071023c18255fd9dbc80e5a1c98` identifies this supporting real-analysis result as the paper’s lemma `lem:mu_ode3`. Statement credited to @yhay81.

Both functions are defined on $\mathbb R$. Eventual differentiability means that at every point beyond some real threshold the ordinary derivative exists and equals the specified value. The powers are real powers, and all limits are as the real variable tends to $+\infty$.

For any real-valued function with a specified derivative for all sufficiently large inputs, suppose multiplying that derivative by a power with exponent greater than one gives a quantity tending to a real number $a$. The function then tends to a finite value, and multiplying its signed error from that value by the power with exponent one less gives a limit equal to $a$ divided by one minus the original exponent.

**Theorem.** For every pair of functions $f,f'\colon\mathbb R\to\mathbb R$ and every $\nu,a\in\mathbb R$, suppose that $\nu>1$, that $f$ has derivative $f'(t)$ at every sufficiently large $t$, and that $\lim_{t\to+\infty}t^\nu f'(t)=a$. Then there exists $L\in\mathbb R$ such that

$$
\lim_{t\to+\infty}f(t)=L
\qquad\text{and}\qquad
\lim_{t\to+\infty}t^{\nu-1}\bigl(f(t)-L\bigr)=\frac{a}{1-\nu}.
$$

## Proof

### Existence of the limit

Set $g(t)=t^{1-\nu}$. Since $1-\nu=-(\nu-1)$ and $\nu-1>0$, the limit rule for a negative real power gives $g(t)\to0$. For $t>0$, the real-power derivative rule gives $g'(t)=(1-\nu)t^{-\nu}$. On this same domain $t^\nu>0$ and $t^\nu t^{-\nu}=1$ by the addition law for real powers.

By eventual differentiability and the convergence of $t^\nu f'(t)$ to $a$, choose $T>0$ such that for every $t\ge T$ the derivative of $f$ is $f'(t)$ and

$$
a-1<t^\nu f'(t)<a+1.
$$

For each real $b$, put $F_b(t)=f(t)-\frac{b}{1-\nu}g(t)$. The denominator is nonzero since $\nu>1$. Differentiation for $t\ge T$ gives

$$
F_b'(t)=f'(t)-bt^{-\nu},\qquad t^\nu F_b'(t)=t^\nu f'(t)-b.
$$

Since $t^\nu$ is positive, these identities and the two bounds show that $F_{a-1}$ has positive derivative and $F_{a+1}$ has negative derivative on the tail. Each function is continuous on $[T,\infty)$ and differentiable on its interior because it has a derivative at every point of the tail. The derivative sign criteria on this convex interval follow from the mean value theorem. For any two points in increasing order, the difference of the function values is their positive distance times the derivative at an intermediate point. Thus $F_{a-1}$ is nondecreasing and $F_{a+1}$ is nonincreasing there.

Since $1-\nu<0$, we have $\frac{a+1}{1-\nu}\le\frac{a-1}{1-\nu}$. Multiplying by $g(t)\ge0$ and subtracting the resulting terms from $f(t)$ gives the first inequality below. The second follows from the monotonicity of $F_{a+1}$.

$$
F_{a-1}(t)\le F_{a+1}(t)\le F_{a+1}(T)\qquad(t\ge T).
$$

Define $G(t)=F_{a-1}(\max\{T,t\})$ on $\mathbb R$. The map $t\mapsto\max\{T,t\}$ is nondecreasing and takes values in $[T,\infty)$, so $G$ is nondecreasing and bounded above by $F_{a+1}(T)$. It tends to the real supremum $L$ of its range. Indeed, for each $\varepsilon>0$ some value of $G$ exceeds $L-\varepsilon$, and every subsequent value lies between that value and $L$. Since $G$ agrees with $F_{a-1}$ for $t\ge T$, we obtain $F_{a-1}(t)\to L$. Adding back $\frac{a-1}{1-\nu}g(t)$, which tends to zero, gives $f(t)\to L$.

### Limit of the scaled error

Apply the zero-over-zero form of l’Hôpital's rule at $+\infty$ to the numerator $f(t)-L$ and denominator $g(t)$. Both tend to zero. On $[T,\infty)$ they have derivatives $f'(t)$ and $(1-\nu)t^{-\nu}$, respectively. The denominator derivative is nonzero there, since $1-\nu<0$ and $t^{-\nu}>0$. The ratio of derivatives has the required limit, because for $t>0$

$$
\frac{f'(t)}{(1-\nu)t^{-\nu}}=\frac{t^\nu f'(t)}{1-\nu}\longrightarrow\frac{a}{1-\nu}.
$$

The rule therefore gives the same limit for $(f(t)-L)/g(t)$. For $t>0$ the reciprocal of $g(t)$ is $t^{\nu-1}$, so this quotient is precisely the scaled error in the theorem.

## Lean statements

- `OMA.S_arxiv_2501_05437.main` states the eventual derivative and derivative-limit hypotheses and asserts the existence of the finite limit with the specified scaled error. [Lean statement](statement.lean)
- `OMA.solution` proves that statement. It uses `monotoneOn_of_deriv_nonneg` and `antitoneOn_of_deriv_nonpos` for the derivative sign criteria on the tail, `tendsto_atTop_ciSup` for the limit of the bounded nondecreasing function $G$, and `HasDerivAt.lhopital_zero_atTop` for the scaled error. [Lean proof](proof.lean)

## References

[Source problem](<https://arxiv.org/abs/2501.05437>) — Mark Haskins, Rowan Juneman, Johannes Nordström  
Formal statement — credited to @yhay81
