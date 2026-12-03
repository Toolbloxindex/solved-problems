# Vertex counts, recurrence and generating function for two fans of rays

## Source and exact scope

In OEIS A338042, introduced by Lars Blomberg in 2020, two centers each emit $n$ evenly spaced rays, starting with the horizontal outward ray. The checked model takes the centers to be $(-1,0)$ and $(1,0)$. A ray reaching the other center terminates there, which concerns the inward horizontal rays when $n$ is even. The vertices are the two centers and the distinct crossings above and below their common line. The proof verifies the parity formulas, recurrence and ordinary generating function recorded by Stefano Spezia. [OEIS A338042](https://oeis.org/A338042) · [Fried, 2026](https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.html)

**Theorem.** Let $a_n$ count these vertices for $n\ge1$ and put $a_0=0$. Then
$$
4a_n=
\begin{cases}
n^2+7,&n\text{ odd},\\
n^2-6n+16,&n\text{ even},
\end{cases}
\qquad(n\ge1).
$$
For $n>5$, $a_n=a_{n-1}+2a_{n-2}-2a_{n-3}-a_{n-4}+a_{n-5}$. As a formal power series over $\mathbb Z$,
$$
(1-x)^3(1+x)^2\sum_{n\ge0}a_nx^n
=2x(1-x^2-x^3+2x^4).
$$

## Proof

### Crossings and their count

Put $m=\lfloor(n-1)/2\rfloor$. The left upper rays have angles $\pi-\alpha_s$, and the right upper rays have angles $\alpha_t$, where $\alpha_j=2\pi j/n$ and $1\le s,t\le m$. The angles $\alpha_j$ lie strictly between $0$ and $\pi$, so their sines are positive. At height $y>0$, the horizontal coordinate on the left ray is $-1-y\cot\alpha_s$ and on the right ray is $1+y\cot\alpha_t$. The ray distances there are the positive numbers $y/\sin\alpha_s$ and $y/\sin\alpha_t$, respectively.

A crossing occurs exactly when their common height $y=-2/(\cot\alpha_s+\cot\alpha_t)$ is well-defined and positive. The sum of cotangents has the sign of $\sin(\alpha_s+\alpha_t)$ because multiplying by $\sin\alpha_s\sin\alpha_t$ gives that sine. On $0<\alpha_s+\alpha_t<2\pi$ this sign is negative exactly when the sum exceeds $\pi$. Thus an admissible pair is one with $n<2(s+t)$. Each such pair gives one crossing. Conversely a crossing determines both cotangents from its two coordinates, and cotangent is strictly decreasing on $(0,\pi)$. Thus it determines the indices uniquely. Reflection across the horizontal axis gives a separate set of equally many lower crossings. On the horizontal axis itself the only vertices are the centers.

Write $u=m-s$, $v=m-t$ and $K=\max(0,2m-\lfloor n/2\rfloor)$. The inequality is equivalent to $u+v<K$ for nonnegative integers $u,v$. These automatically satisfy $u,v<m$ whenever any such pair exists, since $K\le m$. The count of pairs is $\sum_{u=0}^{K-1}(K-u)=K(K+1)/2$. Therefore $a_n=2+K(K+1)$. For $n=2j+1$, $K=j$, and for $n=2j\ge4$, $K=j-2$. At $n=2$, $K=0$ and the even formula also gives two. This yields the stated formulas.

### Recurrence and series

Let $P(n)=n^2+7$ and $Q(n)=n^2-6n+16$. For $n>5$ the six indices in the proposed recurrence are all positive. If $n$ is odd, four times the difference between the two sides is
$$
P(n)-2P(n-2)+P(n-4)-Q(n-1)+2Q(n-3)-Q(n-5).
$$
The two second differences with step two each equal eight and cancel. For even $n$ the polynomials interchange, so the same calculation applies. Lean checked both parity substitutions and the polynomial arithmetic.

The denominator expands to $1-x-2x^2+2x^3+x^4-x^5$. In the product of this polynomial with $\sum_{n\ge0}a_n x^n$, all coefficients above degree five vanish by the recurrence. For degrees zero through five the input coefficients are $(0,2,2,4,2,8)$, from the formulas and the convention at zero. Multiplying gives $(0,2,0,-2,-2,4)$ in those degrees. Lean checked each of these six finite coefficient cases. The result is the stated polynomial, proving the series identity.

## Lean statements

`OMA.S_oeis_a338042.main` states the parity formulas, recurrence and polynomial series identity. `fan_upper_image` and `fan_point_inj` give the crossing bijection, `fan_formula` gives the counts, and `fan_recurrence` and `fan_series` give the sequence identities. `OMA.solution` proves all three assertions. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a338042/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a338042/proof.lean)
