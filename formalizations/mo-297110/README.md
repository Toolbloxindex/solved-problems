# Inequality for the global dimension: formal statement

[Source problem](https://mathoverflow.net/questions/297110) (2018)

Let $A$ be a finite dimensional algebra with finite global dimension g and Loewy length l and dimension of the Jacobson radical being r. Do we have $g \leq r-(l-2)$ ?

## What the formal statement says

For any finite-dimensional associative unital algebra $A$ over a field $K$, let $g$ be its finite left global dimension, let $\ell$ be the least nonnegative integer with $J(A)^\ell=0$ for the Jacobson radical $J(A)$, and put $r=\dim_K J(A)$. Then $g\leq r-(\ell-2)$ as an inequality in the integers.

## Scope notes

The base field is arbitrary. The algebra is associative and unital and may be noncommutative. Finite dimensionality is finite. The finite global dimension is the least natural uniform projective-dimension bound for left modules in module cat, including dimension zero for the zero algebra. The Loewy length is the least natural exponent for which the corresponding ideal power of jacobson A is zero, with the zeroth power the unit ideal. The radical dimension is finite module dimension over the base field after restricting scalars. The inequality is evaluated in the integers.

The following material from the source is outside the formal statement. The cited bound for monomial algebras and the comment's bound and problem in terms of the dimension of the whole algebra.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `932b53b19e1b13f5009a8e46442ebf901253ec7f`. The [Lean statement](statement.lean) has SHA-256 `675982238d8984944684b3c07294a444d9758a40987b5cf831830adf8e02013c`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-297110)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
