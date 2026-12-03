# Pointwise convolution evolution with a uniform spectral gap converges to zero in $L^1$

## Source and exact scope

The [2012 MathOverflow problem](https://mathoverflow.net/questions/101969) asks whether pointwise solutions of a matrix convolution evolution can fail to converge in $L^1$ despite the stated uniform spectral gap. The checked assertion concerns the pointwise evolution for bounded integrable slices, with derivatives on the half-line, including the right derivative at zero. It uses entrywise Lebesgue integrals and Fourier phase $e^{i\xi x}$.

**Theorem.** Let $A$ be a real $n\times n$ matrix and $h:\mathbb R\to M_n(\mathbb R)$ a continuous bounded entrywise integrable matrix kernel. Suppose all eigenvalues of $A$ and of $A+\widehat h(\xi)$ for every real $\xi$ have real part at most $-\epsilon$ for one $\epsilon>0$. If all slices $q(\tau,\cdot):\mathbb R\to\mathbb R^n$ are bounded and integrable and
$$
\partial_\tau q(\tau,x)=Aq(\tau,x)+\int_{\mathbb R}h(x-y)q(\tau,y)\,dy
$$
pointwise for $\tau\ge0$, then the slices converge to zero in $L^1$ as $\tau\to\infty$.

## Proof outline

The complete checked argument is in Lean. It verifies the passage from pointwise time derivatives to a Banach-space differential equation, then controls the spectrum using convolution operators.

### From pointwise slices to an $L^1$ evolution

Complexify the slice coordinates and take the Banach space of $n$ copies of $L^1(\mathbb R)$ with maximum norm. Let $D$ be the operator given by the matrix $A$ and convolution with the entries of $h$. It is bounded by the $L^1$ convolution inequality, obtained by integration of the product bound and translation invariance. Write $Q(\tau)$ for the slice class.

First consider the curve $U(t)=Q(t^2)$ for real $t$. The pointwise derivative of this curve is represented by $2tD U(t)$, including at zero by the one-sided derivative of the original curve. On a time neighborhood with bounded $\|U(t)\|$, the derivative has bounded $L^1$ norm. Measurability in space for each time and continuity in time for each space point give joint measurability up to a null set. One can approximate in time by a countable collection of rational-time slices, and then take difference quotients to obtain a jointly measurable derivative. Over a compact time interval in the neighborhood, Fubini gives an integrable derivative on almost every spatial fiber. The fundamental theorem for differentiable functions with integrable derivatives on the interval gives the integrated equation on these fibers. Integrating their differences first gives a Lipschitz bound in $L^1$. Then the $L^1$ derivative candidate $2tDU(t)$ is continuous, and the integral identity gives the claimed Banach derivative. Consequently on an interval of local boundedness the curve is given by $U(b)=\exp((b^2-a^2)D)U(a)$.

Fatou's lemma applied coordinatewise makes each norm sublevel for $U(t)-W$ closed for fixed $W$. Therefore the exponential formula extends to finite endpoints of an interval on which it holds: the norm of the difference from the limiting value must vanish at such an endpoint. On bounded time intervals the exponential formula gives a uniform bound $\|U(b)\|\le C\|U(a)\|$ whenever the intervening open interval is in the set of locally bounded times. If that set has a nonempty closed complement, Baire's theorem on the complement, covered by closed norm sublevels, gives a relative open piece of bounded norm. For times of local boundedness sufficiently close to its center, use a nearest point of the complement in that piece and the endpoint estimate. This gives a bounded full neighborhood of a time in the complement, a contradiction. Thus the Banach differential equation holds everywhere for $U$. Applying the chain rule with $t=\sqrt\tau$ gives $Q'(\tau)=DQ(\tau)$ for $\tau>0$.

### The spectral estimate

Work with the scalar convolution operators and translations in the bounded operator algebra on complex $L^1$. They generate a commutative closed unital algebra. A character on it either annihilates all convolution operators or restricts on them to Fourier evaluation. Indeed choose a convolution kernel on which the character is nonzero. Its translates have character values obtained by multiplication by the character of the translation operator. Translation is continuous in the $L^1$ norm on that kernel, so these multiplicative scalars form a continuous character of $\mathbb R$, bounded because translations have operator norm one. They equal $e^{i\xi t}$ for some $\xi$. Integrating translates of the chosen kernel against another $L^1$ kernel, and cancelling the nonzero value, gives the Fourier formula for the latter.

View $D$ as the block action of a matrix over this commutative algebra. Invertibility of the determinant of $zI-A-h$ implies matrix invertibility by the adjugate formula and hence invertibility of $zI-D$. A noninvertible determinant is killed by some character of the commutative complex Banach algebra. Character evaluation gives the determinant of $zI-A$ or of $zI-A-\widehat h(\xi)$, depending on whether the character annihilates the convolution ideal. Thus every spectral point of $D$ has real part at most $-\epsilon$.

Spectral mapping makes the spectral radius of $e^D$ strictly less than one, so its powers tend to zero in norm by the spectral-radius formula. The factors $e^{sD}$ for $0\le s\le1$ are uniformly bounded. This yields $Q(\tau)=e^{(\tau-1)D}Q(1)\to0$ in the product of $L^1$ spaces. The integral of the original slice norm is at most the sum of the coordinate $L^1$ norms, which tends to zero as well.

## Lean statements

OMA.S_mo_101969.main asserts existence of a family satisfying the hypotheses with no integrable limit. The checked negation is proved by establishing convergence to zero. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-101969/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-101969/proof.lean)
