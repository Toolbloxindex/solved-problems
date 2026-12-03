# Integral $x$-coordinates of rational points on the MathOverflow 256854 curve are divisible by 3

## Source and exact scope

M C asks for a classification of all rational points on this hyperelliptic curve. [MathOverflow problem 256854](https://mathoverflow.net/questions/256854)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, with the credit “statement submitted by @Genbox”.

This supporting result rules out any affine rational point whose first coordinate is an integer outside the multiples of three. The classification also requires determining which multiples occur and treating noninteger rational first coordinates.

**Theorem.** Let $x\in\mathbb Z$ and $y\in\mathbb Q$. If the following equality holds in $\mathbb Q$, with $x$ viewed as a rational number, then $3\mid x$ in $\mathbb Z$.

$$
y^2=x^5-6x^3+\frac{2}{9}x^2-3x
$$

## Proof

Let $x\in\mathbb Z$ and $y\in\mathbb Q$, and assume the displayed curve equation. Set

$$
m=3(3x^5-18x^3-9x)+2x^2\in\mathbb Z.
$$

Multiplying the curve equation by $9$ gives $(3y)^2=9y^2=m$ in $\mathbb Q$.

Write $3y=a/d$ in lowest terms with $a\in\mathbb Z$ and $d\in\mathbb Z_{>0}$. Since $a$ and $d$ are coprime, their squares are coprime, so the reduced denominator of $(3y)^2$ is $d^2$. The reduced denominator of $m$ is $1$. Thus $d^2=1$, and positivity gives $d=1$. Hence $3y$ equals an integer $z$. Substitution gives $z^2=m$ in $\mathbb Z$ by injectivity of the inclusion of $\mathbb Z$ into $\mathbb Q$.

Reduce $z^2=m$ modulo $3$, and write $\bar z$ and $\bar x$ for the residue classes of $z$ and $x$. Lean checks that $3=0$ in $\mathbb Z/3\mathbb Z$, so the term in $m$ with a factor of $3$ vanishes and we obtain

$$
\bar z^2=2\bar x^2\quad\text{in }\mathbb Z/3\mathbb Z.
$$

Lean checks that $a^2=2b^2$ implies $b=0$ for all nine ordered pairs of residue classes $(a,b)\in(\mathbb Z/3\mathbb Z)^2$. The squares of $0,1,2$ are $0,1,1$, respectively, so for $b=1$ or $b=2$ the right-hand side is $2$ and no $a$ satisfies the equality. For $b=0$ the equality holds only at $a=0$, so $(0,0)$ is the only pair satisfying the equality.

Taking $a=\bar z$ and $b=\bar x$ gives $\bar x=0$. An integer has zero residue modulo $3$ exactly when it is a multiple of $3$, so $3\mid x$.

## Lean statements

- `OMA.S_mo_256854.main` states the divisibility conclusion for every integer $x$ and rational $y$ satisfying the curve equation. [Lean statement](statement.lean)
- `mo256854_int_of_int_square` is the private lemma that a rational number whose square equals an integer is itself an integer. It compares reduced denominators and uses `Rat.den_eq_one_iff` to identify the rational number with its integer numerator. [Lean proof](proof.lean)
- `OMA.solution` proves the type of `OMA.S_mo_256854.main`. It applies the private lemma to $3y$, checks the residue implication, and uses `ZMod.intCast_zmod_eq_zero_iff_dvd` to turn the zero residue into integer divisibility. [Lean proof](proof.lean)
