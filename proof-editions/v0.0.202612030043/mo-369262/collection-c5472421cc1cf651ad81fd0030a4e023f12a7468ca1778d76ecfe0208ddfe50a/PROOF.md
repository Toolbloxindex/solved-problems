# A zero-noise quadratic counterexample to a square-root distance bound

## Source and exact scope

The MathOverflow problem by gradstudent considers the recursion $x_{t+1}=x_t-\nabla f(x_t)+\xi$, where $x^*$ is a global minimizer and $\xi$ is random noise. The proposed estimate pairs a distance threshold of order $\sqrt{\lambda+T+\|x_0-x^*\|^2}$ with a tail probability bound of order $T e^{-\lambda^2/T}$, with arbitrary $\lambda>0$ and starting point $x_0$. The problem asks whether this behavior is generic and which large classes of functions are known to exhibit it. [MathOverflow problem](https://mathoverflow.net/questions/369262)

The statement submitted by @Genbox is recorded at upstream repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

This supporting result concerns the distance bound for a single deterministic trajectory. The quadratic has a global minimizer at zero. Starting at one, each unit step with zero noise reverses the sign of the iterate and triples its distance from zero. For every positive multiplier, some iterate is farther from zero than that multiplier times the square root of one plus the number of steps taken.

**Counterexample.** Define $f\colon\mathbb R\to\mathbb R$ by $f(y)=2y^2$ and $x\colon\mathbb N\to\mathbb R$ by $x_n=(-3)^n$. Then $f(0)\le f(y)$ for every $y\in\mathbb R$, and $x_0=1$. For every $n\in\mathbb N$,

$$
x_{n+1}=x_n-f'(x_n).
$$

For every real $C>0$, there exists $n\in\mathbb N$ such that

$$
C\sqrt{n+1}<|x_n|,
$$

where $n+1$ under the square root is interpreted in $\mathbb R$.

## Proof

Since $y^2\ge 0$ for every real $y$, we have $f(y)\ge 0=f(0)$. Also $x_0=(-3)^0=1$. The identity function has derivative $1$ at every real $y$. The power rule for its square and the constant multiple rule give $f'(y)=2(2y\cdot 1)=4y$. Thus for every $n\in\mathbb N$,

$$
x_n-f'(x_n)=x_n-4x_n=-3x_n=(-3)^{n+1}=x_{n+1}.
$$

We show by induction that $n+1\le 3^n$ for every $n\in\mathbb N$, with the inequality taken over the reals. At $n=0$, both sides are $1$. If $n+1\le 3^n$, then

$$
3^{n+1}=3\cdot 3^n\ge 3(n+1)\ge n+2,
$$

where the last inequality follows from $2n+1\ge 0$. Multiplicativity of absolute value gives $|(-3)^n|=|-3|^n=3^n$. Lean verifies the initial value $(-3)^0=1$, the induction base case $0+1\le 3^0$, and the identity $|-3|=3$ by numeric normalization. These checks use real arithmetic with natural-number exponents.

Fix $C>0$. By the Archimedean property, there is a natural number $n$ whose real value satisfies $n>C^2$. Set $s=\sqrt{n+1}$. The argument of the square root is nonnegative, so $s\ge 0$ and $s^2=n+1$. If $C\ge s$, both $C-s$ and $C+s$ are nonnegative, giving

$$
C^2-(n+1)=C^2-s^2=(C-s)(C+s)\ge 0.
$$

This contradicts $C^2<n+1$. Hence $C<s$, and $s>0$ because $C>0$. Multiplying the strict inequality by $s$ and applying the inductive bound gives

$$
C\sqrt{n+1}=Cs<s^2=n+1\le 3^n=|x_n|.
$$

## Lean statements

- `OMA.S_mo_369262.main` states the global minimum, initial value, recursion, and failure of a uniform square-root bound for the explicit quadratic and sequence. [Lean statement](statement.lean)
- `mo369262_deriv` computes the derivative of $y\mapsto 2y^2$ at every real point as four times that point.
- `mo369262_pow_bound` states that $n+1\le 3^n$ over the reals for every natural number $n$.
- `OMA.solution` proves the type of `OMA.S_mo_369262.main` using these two lemmas. [Lean proof](proof.lean)
