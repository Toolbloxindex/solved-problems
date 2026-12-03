# The convolution evolution converges in $L^1$

Let $h$ be a continuous bounded integrable matrix kernel on the real line, and let $q(t,x)$ be pointwise differentiable in nonnegative time and satisfy
$$
\partial_t q=Aq+h*q.
$$
Assume each time slice is bounded and integrable, and that the eigenvalues of $A$ and of every $A+\widehat h(\xi)$ have real part at most $-\varepsilon$ for a fixed $\varepsilon>0$. Then $q(t,\cdot)$ tends to zero in $L^1$.

## The pointwise equation is an equation in $L^1$

Write $Q(t)$ for the $L^1$ class of the time slice and $D$ for the bounded operator $A+h*$. First work on a time interval on which $\|Q(t)\|_1$ is locally bounded. The pointwise derivative is jointly measurable up to a null set. Indeed the time slices are measurable in space, time dependence is pointwise continuous, and difference quotients converge to the derivative. The norm of the derivative in $L^1$ is bounded by $\|D\|\|Q(t)\|_1$. Fubini gives a time-integrable derivative on almost every spatial fiber over a compact subinterval. Applying the fundamental theorem of calculus for the everywhere differentiable slices yields
$$
Q(b)-Q(a)=\int_a^b DQ(s)\,ds.
$$
The identity first implies local Lipschitz continuity in $L^1$, then continuity of $DQ$, and hence differentiability of $Q$ with derivative $DQ$. It follows that on such an interval $Q(t)=e^{(t-a)D}Q(a)$.

To see that local boundedness holds on the whole positive time axis, let $G$ be the open set where it holds. Fatou's lemma and pointwise time continuity make every norm sublevel closed. More generally, if $Q$ agrees on an interval with a continuous $L^1$ curve, it agrees at each finite endpoint in the time domain, by applying Fatou to the difference from the endpoint value of the continuous curve. Thus whenever the open interval between $a$ and $b$ lies in $G$, the exponential identity extends to both endpoints. In a bounded neighborhood of any positive time this gives a uniform estimate $\|Q(b)\|_1\le C\|Q(a)\|_1$.

If the relatively closed complement of $G$ is nonempty, apply Baire's theorem to its covering by the closed norm sublevels. A nonempty relative neighborhood in that complement has bounded norm. For every time sufficiently near its center but in $G$, a nearest point of the complement lies in the same bounded neighborhood. The open interval between the two times lies in $G$, so the endpoint estimate bounds the norm at the time in $G$ too. This gives a bounded full neighborhood of a point in the complement, a contradiction.

## The spectrum of the operator

Complexify the space and use the commutative unitized convolution algebra $\mathbb C1+L^1(\mathbb R)$, acting on $L^1$ by scalar multiples of the identity and convolution. Its characters either kill the convolution ideal or evaluate it by a Fourier transform. For the latter claim, a character nonzero on that ideal sends translates of a chosen kernel with nonzero character value to scalar multiples of that value. These multipliers form a continuous bounded group character $t\mapsto e^{i\xi t}$. Integrating the translates against a second kernel and dividing by the original character value gives Fourier evaluation.

View $D$ as the representation of the matrix $A+h$ over this algebra. If $zI-A-h$ fails to be invertible in the matrix algebra, its determinant is killed by a character. Therefore the spectrum of the represented operator is contained in the union of the spectra of $A$ and the matrices $A+\widehat h(\xi)$. All these eigenvalues have real part at most $-\varepsilon$. Spectral mapping for the operator exponential gives spectral radius at most $e^{-\varepsilon}<1$ for $e^D$. The spectral-radius formula then gives decay of the integer powers, and boundedness of $e^{sD}$ for $0\le s\le1$ gives $\|e^{tD}\|\to0$. Apply this to $Q(t)=e^{(t-1)D}Q(1)$ for $t\ge1$.

[Source problem](https://mathoverflow.net/questions/101969)
