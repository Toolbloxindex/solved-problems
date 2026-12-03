# Continuous Fejér–Riesz factorization on the circle

Let $p_x(z)=\sum_{k=-N}^{N}c_k(x)z^k$ be real and nonnegative for $|z|=1$, with continuous coefficients on a compact parameter space. We construct a degree at most $N$ polynomial factor with continuous coefficients.

Use the Cayley coordinate $z=(t+i)/(t-i)$ and set
$$
P_x(t)=(t^2+1)^N p_x\left(\frac{t+i}{t-i}\right).
$$
The denominators cancel term by term, giving a polynomial of degree at most $2N$ with continuous coefficients. Its values on the real axis are nonnegative, so it has real coefficients. Every real root of a nonzero $P_x$ has even multiplicity, and the other roots occur in conjugate pairs. Select the lower-half-plane roots and half the multiplicity at real roots. This gives a factor $Q_x$ for which $P_x(t)=|Q_x(t)|^2$ on the real axis. Normalize its phase by requiring $Q_x(i)$ to be real and positive. The resulting factor is unique, and the zero polynomial has zero factor.

The coefficients of $Q_x$ vary continuously. For a factor $Q$ without roots in the open upper half-plane and with degree at most $N$, its root product gives, for $\operatorname{Im}z>0$,
$$
|Q(v)|\le \left(1+\frac{|v-z|}{\operatorname{Im}z}\right)^N|Q(z)|.
$$
Conversely, these inequalities exclude upper-half-plane roots for any nonzero $Q$. They show that the root restriction, allowing the zero polynomial, is closed on coefficient space. The condition $Q(i)\in[0,\infty)$ is closed also. Choose $N+1$ distinct real numbers $t_j$. In a neighborhood of any given parameter the values $P_x(t_j)$ are bounded, so the values $Q_x(t_j)$ are bounded. Polynomial interpolation then bounds the coefficients of $Q_x$ there. On a closed coefficient ball containing these factors, the constraints and all the equations $|Q(t)|^2=P_x(t)$ give a closed graph. A closed graph into this compact ball gives continuity, since projection from its product with the parameter space takes closed sets to closed sets. This works also at parameters where $P_x=0$.

Finally define
$$
q_x(z)=\sum_{j=0}^N [t^j]Q_x(t)
\left(\frac{z+1}{2}\right)^j
\left(\frac{z-1}{2i}\right)^{N-j}.
$$
At $z=(t+i)/(t-i)$ this equals $Q_x(t)/(t-i)^N$, so $|q_x(z)|^2=p_x(z)$ there. Continuity extends the equality to $z=1$. The displayed formula makes every coefficient continuous. [Original MathOverflow problem](https://mathoverflow.net/questions/396787)
