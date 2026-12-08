### The trace product on the irreducible torus

In the special linear or unitary cover choose an eigenbasis of the cyclic Sylow subgroup. Its matrices are $D(t)=\operatorname{diag}(t,t^r,t^{r^2})$ for $t^n=1$, where $r=q\bmod n$ in the linear case and $r=-q\bmod n$ in the unitary case. For a lift of $g$, set $f(t)=\operatorname{tr}(D(t)g)$ and $h(t)=\operatorname{tr}((D(t)g)^{-1})$. The product $B=fh$ is invariant under the central scalar used in a lift. Its Fourier support lies in $\{0\}\cup\Delta$, where $\Delta=(1-r)L$. If $Pg$ consists entirely of $p$-elements, each value of $B$ has the form $3+\sum_{d\in\Delta}u^d$ for a nonidentity $n$th root $u$. This gives at most $(n-1)/6$ allowed values. The six differences in $\Delta$ are distinct. If $B$ is constant, each product of coefficients at distinct eigenlines in $f$ and $h$ vanishes. Frobenius permutes the three eigenlines transitively, so one of $f,h$ is identically zero and $B=0$.

### Two criteria for the defining characteristic

A generalized Vandermonde determinant on seven distinct $n$th roots factors as the ordinary Vandermonde times an integer polynomial. At seven inputs equal to 1, the quotient is the Vandermonde in the seven frequency exponents divided by $\prod_{k=0}^6 k!$. This is a unit modulo $p$ because the exponents are distinct modulo $p$. Reduction of the cyclotomic integers at a prime over $p$ therefore proves that each determinant is nonzero in characteristic zero. Hadamard's inequality bounds the integer norm of the determinant by $7^{7\varphi(n)/2}$. Above this bound, a nonconstant $B$ can reach each allowed value at most six times, so it cannot cover all $n$ inputs. Constancy would force $B=0$, while the same norm bound keeps every allowed value nonzero. The quotient-generation criterion gives the same contradiction by lifting the vanishing Fourier coefficients to the integers. Reduction at $\zeta=1$ modulo $p$ sends each allowed value to 9, which rules out zero for the lifted constant.

### Orders 19, 31, 37 and 49

For the three prime orders, seven initial values determine the entire trace-product sequence by its characteristic polynomial. For order 49, seven samples on the subgroup of order 7 determine the sequence by Fourier inversion. The norms of differences from allowed values restrict the possible defining primes. At each remaining prime, two order-three recurrences track the ordered pair $(f,h)$ with the possible central scalars included. The exact enumeration rejects all 216,000 candidate triples of initial pairs across 11 order-characteristic cases. The paper gives the exhaustive inputs, the algebraic reduction and the replay commands.

### The cyclic Sylow 3-subgroups

For the indicated groups, the Sylow matrices are $\operatorname{diag}(1,t,t^{-1})$ for $t^{|P|}=1$. The trace and inverse trace coincide on an all-3-element coset and take at most $(|P|-1)/2$ values. A nonconstant Laurent polynomial supported on $\{-1,0,1\}$ takes any fixed value at most twice. Both traces must therefore be constant. The diagonal cofactor equations and the linear or unitary form then force the constant to be $1$ or $-1$. Neither value can be the trace $1+u+u^{-1}$ of a nonidentity element of 3-power order.

The PDF gives the full proofs and the arithmetic verification.
