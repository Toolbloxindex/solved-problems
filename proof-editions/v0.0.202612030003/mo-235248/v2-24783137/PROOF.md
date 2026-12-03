# A $3$-adic counterexample to henselization under nonnegative truncation

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/235248) (2016).

The polynomial and Laurent polynomial rings have coefficients in $\mathbb Z_3$. In either case the completed ring consists of compatible families of finite reductions modulo $3^k$. The henselization in the statement consists of quotients $b/s$ of compatible elements integral over the original ring, with $s\equiv1\pmod 3$.

**Counterexample.** In the Laurent case there is an element of this henselization whose part with exponents at least zero lies outside the polynomial henselization.

## Proof

### A square root in the Laurent ring

Put $u=3(z+z^{-1}-12)$ and
$$
q=1-4u=145-12z-12z^{-1}.
$$
In the restricted $3$-adic Laurent series ring choose the square root $F$ of $q$ congruent to one modulo $3$. One construction uses iteration of $c\mapsto1+uc^2$ from zero. The successive differences are divisible by successive powers of $u$, so at each level modulo $3^k$ the iteration stabilizes and is compatible with reduction. Its limit satisfies $c=1+uc^2$, making $F=1-2uc$ the desired square root. The monic equation $F^2=q$ shows $F$ is integral over the original Laurent polynomials and therefore belongs to the specified henselization, taking denominator one.

Let $G$ be the power series obtained by retaining the terms of $F$ with exponent at least zero. If $G$ belonged to the unary henselization, it would be algebraic over $\mathbb Q_3(z)$. In fact its reductions would give a coefficientwise identity $sG=b$ in $\mathbb Z_3[[z]]$. Both $b$ and $s$ would be algebraic over $\mathbb Q_3(z)$ by their monic equations, and $s$ would be nonzero since it reduces to one. It suffices to rule out algebraicity even over the rational function field with algebraically closed coefficients extending $\mathbb Q_3$.

### The differential equation for the retained terms

Put $P=zq=(z-12)(1-12z)$. Differentiating $F^2=q$ by the Euler operator $z\,d/dz$ gives
$$
2zP F'=(zP'-P)F.
$$
The calculation can be performed at every reduction stage and then read coefficientwise over $\mathbb Z_3$. The operator $2P(z\,d/dz)-(zP'-P)$ raises an exponent by at most two. Therefore the terms of $F$ with negative exponent make no contribution to its coefficients of degree $2$ or higher. Thus
$$
A G'=B G+R,\qquad A=2zP,\quad B=12-12z^2,
$$
where $R$ has degree at most one. Its constant coefficient is $-12G(0)\ne0$, since $F\equiv1$ modulo $3$.

### No algebraic solution

If $G$ were algebraic, the mean of its conjugates over the rational function field would be a rational solution of the same inhomogeneous equation. Indeed characteristic zero makes the extension separable, the derivative extends uniquely to algebraic elements, and the conjugates all satisfy the equation. Taking their average preserves the forcing term $R$.

A rational solution cannot have a finite pole. At a pole $a$ of order $m>0$, comparing leading powers in the equation first forces $A(a)=0$. The zeros of $A$ are simple, so the next comparison gives $-mA'(a)=B(a)$. At $a=0$ this would give $2m=1$. At $a=12$ or $a=1/12$ it would give $2m=-1$. Both are impossible for a positive integer $m$.

Over algebraically closed coefficients, a rational solution without finite poles is a polynomial. A nonzero polynomial of degree $d$ and leading coefficient $c$ gives coefficient $(12-24d)c$ in degree $d+2$ of $AG'-BG$. This is nonzero and has degree at least two, contrary to the degree bound on $R$. The zero polynomial does not solve the equation either since $R\ne0$. This rules out algebraicity and proves the claim about $G$.

## Lean statements

- `OMA.S_mo_235248.main` states the proposed closure under nonnegative truncation and defines both henselizations. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-235248/statement.lean).
- `OMA.disproof` constructs the counterexample at $p=3$. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-235248/proof.lean).
