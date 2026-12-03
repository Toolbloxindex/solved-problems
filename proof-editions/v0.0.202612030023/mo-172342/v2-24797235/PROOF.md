# The first four Taylor coefficients of the reciprocal Gamma function at zero

## Source and exact scope

The MathOverflow problem “Computing Reciprocal Gamma” asks for a derivation of the Taylor series of the reciprocal Gamma function at the origin. [MathOverflow problem](https://mathoverflow.net/questions/172342)

The Lean statement, credited to @max-otc, gives the coefficients of degrees $0$ through $3$ of the requested series. The Lean proof is credited to @Toolbloxindex. For $z\in\mathbb C$, set $R(z)=\Gamma(z)^{-1}$ using Lean's complex Gamma function. Lean sets $\Gamma(z)=0$ at the nonpositive integers, where the classical Gamma function has poles. With $0^{-1}=0$ in Lean, $R$ agrees there with the entire reciprocal Gamma function. Write $R^{(n)}$ for the $n$th complex derivative, with $R^{(0)}=R$. The Taylor coefficient of degree $n$ at the origin is $R^{(n)}(0)/n!$. Write $\gamma$ for the Euler–Mascheroni constant and regard $\gamma$ and $\pi$ as complex numbers in the coefficient identities.

**Theorem.** For the function $R$ just defined, the four identities are

$$
\frac{R^{(0)}(0)}{0!}=0,\qquad
\frac{R^{(1)}(0)}{1!}=1,\qquad
\frac{R^{(2)}(0)}{2!}=\gamma,\qquad
\frac{R^{(3)}(0)}{3!}=\frac{\gamma^2}{2}-\frac{\pi^2}{12}.
$$

## Proof

### The derivative of Gamma at one

For $x>0$, set $L(x)=\log\Gamma(x)$, using the real Gamma function and the real logarithm. Mathlib gives differentiability of the real Gamma function away from the nonpositive integers, and positivity on the positive real axis. Thus $L$ is differentiable at every $x>0$ by the logarithm rule. The Gamma recurrence $\Gamma(x+1)=x\Gamma(x)$ and the logarithm product rule give

$$
L(x+1)=\log x+L(x),\qquad
L'(x+1)=\frac1x+L'(x).
$$

The derivative identity follows because the function identity holds on a neighborhood of each $x>0$ and the translation $x\mapsto x+1$ has derivative $1$. Write $H_n=\sum_{k=1}^n 1/k$ with $H_0=0$. Starting at $n=0$, apply the derivative recurrence at $x=n+1$ to pass from $n$ to $n+1$. This gives $L'(n+1)=L'(1)+H_n$ for every integer $n\ge 0$. The function recurrence also gives the secant slope $\log x$ on $[x,x+1]$.

Mathlib supplies convexity of $L$ on $(0,\infty)$. For every integer $n\ge 1$, both intervals $[n,n+1]$ and $[n+1,n+2]$ lie in this domain, and $L$ is differentiable at their common endpoint $n+1$. The preceding secant slope is at most the derivative at that endpoint, which in turn is at most the following secant slope. Substituting the slopes and the derivative formula yields

$$
\log n-H_n\ \le\ L'(1)\ \le\ \log(n+1)-H_n.
$$

The imported harmonic-number limits give $H_n-\log n\to\gamma$ and $H_n-\log(n+1)\to\gamma$ as $n\to\infty$. Both bounds therefore tend to $-\gamma$, forcing $L'(1)=-\gamma$. The logarithm derivative rule gives $L'(1)=\Gamma'(1)/\Gamma(1)=\Gamma'(1)$ since the real Gamma function has value $1$ there.

The complex Gamma function is differentiable at $1$ and agrees with the real Gamma function on the real axis. Composing with the inclusion $\mathbb R\hookrightarrow\mathbb C$ gives a derivative along the real axis equal to the complex derivative at $1$, since the inclusion has derivative $1$. By agreement with the real function and uniqueness of that derivative, the complex Gamma derivative at $1$ is also $-\gamma$.

### Constant, linear, and quadratic terms

Set $S(z)=R(z+1)$. The imported reciprocal Gamma recurrence gives $R(z)=zS(z)$ for every complex $z$, including $0$. Thus $R(0)=0$, which Lean also obtains directly from its value for Gamma at $0$. Since $\Gamma(1)=1$, we have $S(0)=1$. The translation and inverse derivative rules apply at $0$ because the shifted Gamma function has value $1$ there. They give

$$
S'(0)=-\frac{\Gamma'(1)}{\Gamma(1)^2}=\gamma.
$$

Mathlib gives complex differentiability of $R$ everywhere, hence complex smoothness to every order. The same holds for $S$ by translation. In the iterated product rule for $zS(z)$ at $0$, the only potentially nonzero term at each positive order $n$ differentiates $z$ once and has coefficient $\binom{n}{1}=n$. The term leaving $z$ undifferentiated vanishes at $0$, and derivatives of $z$ above order one vanish. For $n=1,2$, this gives $R'(0)=S(0)=1$ and $R''(0)=2S'(0)=2\gamma$.

### The cubic term from reflection

The imported complex Gamma reflection identity, in Lean's totalized division convention, reads $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$. Taking reciprocals gives $R(z)S(-z)=\sin(\pi z)/\pi$. Applying $R(-z)=(-z)S(-z)$ now gives the identity of entire functions

$$
R(z)R(-z)=zT(z),\qquad T(z)=-\frac{\sin(\pi z)}{\pi}.
$$

The reflection identity used in Lean is pointwise for all $z$. Inverting its right side uses the totalized identity $(a/b)^{-1}=b/a$, which also applies when the sine vanishes.

The sine and the linear map $z\mapsto\pi z$ are smooth, so $T$ is smooth. The third derivative of sine at $0$ is $-1$. Differentiation after scaling the argument by $\pi$ contributes a factor $\pi^3$ at order three. Since $\pi\ne 0$, it follows that $T^{(3)}(0)=(-1/\pi)\pi^3(-1)=\pi^2$. The fourth derivative of $zT(z)$ at $0$ is consequently $4\pi^2$ by the product rule.

On the other side, $z\mapsto R(-z)$ is smooth by composition, with derivative of order $k$ at $0$ equal to $(-1)^k R^{(k)}(0)$. In the fourth-order product rule for $R(z)R(-z)$ at $0$, let $k$ be the number of derivatives on the second factor. The terms for $k=0,4$ contain $R(0)=0$. Those for $k=1,3$ have coefficient $-4$ each and contain the product $R'(0)R^{(3)}(0)$. The $k=2$ term has coefficient $6$ and contains $R''(0)^2$. Equating the two fourth derivatives gives

$$
-8R'(0)R^{(3)}(0)+6R''(0)^2=4\pi^2.
$$

Substitution of the lower derivatives gives $R^{(3)}(0)=3\gamma^2-\pi^2/2$. Dividing the four derivatives by $0!=1$, $1!=1$, $2!=2$, and $3!=6$, respectively, gives the stated coefficients.

Lean machine-checks the numerical positivity test $0<1$, the product-rule sums over $k=0,\ldots,n$ at orders $n=1,2,4$, and the factorial evaluations for $n=0,1,2,3$. The sums give $S(0)$ and $2S'(0)$ at orders one and two, and the two fourth-derivative expressions in the reflection argument. The remaining simplifications of those expressions are algebraic identities.

## Lean statements

- `OMA.S_mo_172342.main` states the conjunction of the four normalized derivative identities. [Lean statement](statement.lean)
- Within `OMA.ReciprocalGamma`, `logGamma` defines $L$, and `gammaDiffR` and `logGammaDiff` give differentiability on the positive real axis. `logGammaStep`, `derivLogGammaStep`, `derivLogGammaNat`, and `slopeLogGamma` give the logarithmic recurrence, its derivative and harmonic-number consequences, and the unit-interval secant slope. `derivLogGammaOne` identifies the logarithmic derivative at $1$, and `derivGammaOneR` and `derivGammaOneC` give the real and complex Gamma derivatives there. [Lean proof](proof.lean)
- In the same namespace, `reciprocal` and `shifted` define $R$ and $S$. `reciprocalStep` gives the recurrence, and `reciprocalSmooth` and `shiftedSmooth` give smoothness. `shiftedZero` and `shiftedOne` give the value and first derivative of $S$ at $0$. `reciprocalZero`, `reciprocalOne`, and `reciprocalTwo` give the derivatives of $R$ at $0$ of orders zero through two. [Lean proof](proof.lean)
- `OMA.ReciprocalGamma.reflectionSine` defines $T$. In that namespace, `reciprocalReflection` gives the reflection identity, `scaledSineSmooth` and `reflectionSineSmooth` establish smoothness for the scaled sine and $T$, and `reflectionSineThird` evaluates $T^{(3)}(0)$. `reciprocalThree` gives the third derivative of $R$ at $0$. [Lean proof](proof.lean)
- `OMA.solution` proves the type of `OMA.S_mo_172342.main` by normalizing the derivatives by the corresponding factorials. [Lean proof](proof.lean)
