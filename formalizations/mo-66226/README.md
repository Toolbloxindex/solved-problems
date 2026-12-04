# Quasi-algebraic closure: formal statement

[Source problem](https://mathoverflow.net/questions/66226) (2011)

The problem asks for a field that satisfies the homogeneous-polynomial condition but fails the condition for arbitrary polynomials with zero constant coefficient. The source asks, “Is there any $C_1$ field which is not $strongly$ $C_1$?

## What the formal statement says

There is a field $F$ over which, for every $n\ge 0$, each homogeneous polynomial in $n$ variables of positive total degree less than $n$ has a zero other than the zero tuple. Over that same field, some polynomial in $n$ variables for some $n$, with zero constant coefficient and total degree less than $n$, has the zero tuple as its only zero over $F$.

## Scope notes

Fields use Field on a type in an arbitrary universe. A polynomial in n : ℕ variables is an multivariate polynomial (the n indices starting at zero) F, with variable indices from zero through n - 1 when n > 0. The polynomial may omit some of the declared variables. Degree means total degree. Positive total degree expresses nonconstancy, and homogeneous is taken at that degree. Having no constant term means constant coeff P = 0. A nontrivial zero is a tuple different from the zero tuple at which eval vanishes. The zero polynomial has total degree zero.

The following material from the source is outside the formal statement. The examples involving K(X), K((X)), and finite fields.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175777)

## Verification

Accepted by the official LeftToSolve checker at pin `c9a0a129ef21688e17fa03fe4cc9793c66ceafe4`. The [Lean statement](statement.lean) has SHA-256 `e0923cf49d5c2ce527d2b8557a828e9e694a24a450f48d76db934236971d6f55`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-66226)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
