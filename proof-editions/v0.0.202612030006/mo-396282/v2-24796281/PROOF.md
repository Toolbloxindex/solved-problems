# A Denjoy–Perron counterexample for derivatives of continuous $VBG_*$ functions

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/396282) (2021).

**Counterexample.** A real function can agree almost everywhere with the derivative of a continuous $VBG_*$ function on $[0,1]$ and still fail to be Denjoy–Perron integrable. The derivative in the example is nonnegative almost everywhere.

## Proof

Let $C$ be the Cantor staircase, extended by zero to the left of zero and by one to the right of one. It is continuous and nondecreasing and is locally constant off the null Cantor set. Define

$$
S(t)=\sum_{k\ge0}C(t-k).
$$

Near each finite $t$ this is a finite sum. It is continuous and nondecreasing, and locally constant off the union of the integer translates of the Cantor set. For $t\ge0$ one has $S(t)=\lfloor t\rfloor+C(t-\lfloor t\rfloor)$, so $|S(t)-t|\le1$.

For $x>0$ set $F(x)=xS(1/x)-1$ and put $F(0)=0$. The bound on $S(t)-t$ gives $|F(x)|\le x$, hence continuity at zero. On $[a,1]$ for any $a>0$, write $U(x)=S(1/x)$ and $M=U(a)$. For $a\le x\le y\le1$,

$$
|F(y)-F(x)|\le M(y-x)+U(x)-U(y).
$$

The right side is the increment of the continuous increasing function $x\mapsto Mx-U(x)$. It controls the oscillation of $F$ on each subinterval. Summing over any finite collection with disjoint interiors is bounded by the total increment of that function. The intervals $[1/k,1]$ for integers $k\ge1$ and the singleton $\{0\}$ cover the domain by countably many sets of bounded restricted variation. This is the $VBG_*$ property.

For almost every $x>0$, the point $1/x$ is outside the exceptional translates of the Cantor set, since reciprocal maps are locally Lipschitz away from zero. At such an $x$, the factor $S(1/x)$ is locally constant, and $F'(x)=S(1/x)$. Set $g(x)=S(1/x)$ for $x>0$ and $g(0)=0$. It is nonnegative, and on each interval $(2^{-j-1},2^{-j}]$ with $j\ge1$ it is at least $2^{j-1}$, since $S(t)\ge t-1$. Each interval has length $2^{-j-1}$, so the finite step function formed from any $N$ such lower bounds is Henstock integrable with integral $N/4$. Monotonicity would force any finite Henstock integral of $g$ to exceed all these lower bounds. Therefore $g$ is not Denjoy–Perron integrable.

## Lean statements

- `OMA.S_mo_396282.main` states the proposed implication from a continuous $VBG_*$ primitive to Denjoy–Perron integrability. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-396282/statement.lean).
- `OMA.disproof` constructs the primitive and proves that the derivative has no finite gauge integral. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-396282/proof.lean).
