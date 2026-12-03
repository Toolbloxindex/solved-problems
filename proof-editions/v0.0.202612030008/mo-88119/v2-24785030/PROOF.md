# Invertible group-like elements do not force an antipode

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/88119) (2012).

**Counterexample.** There is a coquasitriangular bialgebra over $\mathbb Q$ whose only nonzero element satisfying $\Delta(g)=g\otimes g$ is $1$. In particular every such element is invertible, yet the identity map has no two-sided convolution inverse and the bialgebra has no antipode.

## Proof

### The bialgebra and the form

Take the free associative algebra on four generators $x_{ij}$ for $i,j\in\{0,1\}$. Give the generator matrix its usual matrix coalgebra structure,

$$
\Delta(x_{ij})=\sum_t x_{it}\otimes x_{tj},\qquad \epsilon(x_{ij})=\delta_{ij},
$$

and extend both maps multiplicatively. A word of length $m$ can be written $x_{a,b}$ with row and column strings $a,b$ of length $m$. Its comultiplication is $\sum_i x_{a,i}\otimes x_{i,b}$ with $i$ running over strings of that length. For words $x_{a,b},x_{c,d}$ of lengths $m,n$, set $r(x_{a,b},x_{c,d})$ equal to $1$ if the concatenations $ca$ and $bd$ agree, and $0$ otherwise. Its convolution inverse $s$ is given by the test $ac=db$.

To check the axioms, identify the strings of length $m+n$ with the standard basis of the corresponding word space. The equalities defining $r$ and $s$ are matrix coefficients of the permutation taking the two consecutive blocks to the opposite block order and its inverse. Convolution over the intermediate strings contracts the permutation matrices, so $r*s=s*r=\epsilon\otimes\epsilon$. In $r*\mu*s$ the only surviving intermediate row and column strings are the concatenations $ca$ and $db$, giving $x_{c,d}x_{a,b}$. Here $\mu$ is multiplication and the scalar pairings act in the algebra through the unit. This is the quasi-commutativity identity. For the first multiplication law, write the three input words as $x_{a,b},x_{c,d},x_{e,f}$. Moving the first two blocks past the third gives the test $eac=bdf$. In the convolution the two successive tests are $ea=bi$ and $ic=df$, with a sum over the intermediate string $i$. They are equivalent to the full test, and the length of $i$ fixes the cut uniquely. For the other multiplication law the full test is $cea=bdf$, equivalent to the successive tests $ea=if$ and $ci=bd$. Thus the sums over strings give $r(uv,w)=(r_{13}*r_{23})(u,v,w)$ and $r(u,vw)=(r_{13}*r_{12})(u,v,w)$. The empty word supplies the unit values. Thus the form is coquasitriangular.

### Group-like elements and the obstruction to an antipode

Let $g$ be group-like and write $g_{a,b}$ for its coefficient at $x_{a,b}$. For a fixed positive length, comparing the coefficient of $x_{a,i}\otimes x_{j,b}$ gives $g_{a,i}g_{j,b}=\delta_{ij}g_{a,b}$. If $g_{a,b}\ne0$, then for two distinct strings $i,j$ the two diagonal equalities make $g_{a,i}$ and $g_{j,b}$ nonzero, contradicting the off-diagonal equality. Thus $g$ has only an empty-word coefficient. That coefficient satisfies $\lambda^2=\lambda$, so a nonzero group-like element equals $1$.

If an antipode existed, one convolution identity on $x_{00}$ would give $\sum_t S(x_{0t})x_{t0}=1$. Apply the algebra map taking every generator to zero and the empty word to one. The left side becomes zero while the right side is one. Hence there is no antipode.

## Lean statements

- `OMA.S_mo_88119.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-88119/statement.lean).
- `OMA.disproof` refutes that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-88119/proof.lean).
