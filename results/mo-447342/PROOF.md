# Strict positivity for a nonnegative entire polyharmonic solution

Let $n>2m$ and $m\ge1$. Suppose $u\in C^{2m}(\mathbb R^n)$ is nonnegative, is not identically zero, and satisfies

$$
(-\Delta)^m u=|u|^{4m/(n-2m)}u.
$$

Then $u$ is strictly positive everywhere.

## Radial averages

Fix a center and let $f_j(r)$ be the spherical mean of $(-\Delta)^j u$ about that center, for $0\le j\le m$. Set $p=1+4m/(n-2m)>1$. Jensen's inequality gives $f_m\ge f_0^p$ and $f_0\ge0$. The divergence theorem gives the radial identities

$$
r^{n-1}f'_j(r)=-\int_0^r s^{n-1}f_{j+1}(s)\,ds.
$$

Write $v_j=(-1)^j f_j$. Then $(r^{n-1}v_j')'=r^{n-1}v_{j+1}$. If $v_k$ is eventually bounded below by a positive constant, integrating this identity twice gives $v_{k-1}\to+\infty$ and $v'_{k-1}\ge0$ eventually. Repeating gives the same conclusions at every lower index. The analogous assertions for an eventually negative upper bound follow by replacing $v$ by $-v$.

In particular $v_0$ cannot be forced to tend to $-\infty$, since it equals $f_0$. We now exclude $v_0\to+\infty$. In that case $f_m\ge1$ eventually. If $m$ is odd, $v_m\le-1$ eventually, which would force $v_0\to-\infty$. If $m$ is even, $v_m\ge v_0^p$ and integration gives all $v_j,v'_j$ for $j<m$ nonnegative on a common tail. On any interval $[a,a+h]$ in this tail with $a\ge1$ and $0<h\le1$, the radial weight ratio $(s/r)^{n-1}$ for $a\le s\le r\le a+h$ is at least $2^{1-n}$. Repeated integration starting from $v_m\ge v_0(a)^p$ gives

$$
v_0(a+h)\ge C h^{2m}v_0(a)^p
$$

for a constant $C>0$ depending only on $n,m$. Choose $a$ where $v_0(a)$ is large, and choose $h=(2/C)^{1/(2m)}v_0(a)^{-(p-1)/(2m)}\le1$. This doubles the lower bound for $v_0$ at the next radius. Repeating gives increments bounded by a summable geometric series, while the values grow without bound. Continuity at the finite limiting radius contradicts this. Hence $v_0\to+\infty$ is impossible as well.

Now proceed downward from $f_m\ge0$. If $f_{j+1}\ge0$, the radial identity makes $f_j$ nonincreasing. A negative value of $f_j$ would therefore bound it above by a negative constant on a tail. For $j>0$, the propagation argument for $v$ or $-v$, according to the parity of $j$, forces one of the two excluded divergences of $v_0$. For $j=0$ a negative value directly contradicts $f_0\ge0$. Thus $f_1\ge0$ and $f_0$ is nonincreasing.

If the center were a zero of $u$, then $f_0(0)=0$ and the nonnegative nonincreasing mean would vanish at every radius. A point where $u>0$ lies on a sphere about the zero of positive radius. A relatively open patch of that sphere has positive values by continuity, so its spherical mean is positive, a contradiction.

[Source problem on MathOverflow](https://mathoverflow.net/questions/447342)
