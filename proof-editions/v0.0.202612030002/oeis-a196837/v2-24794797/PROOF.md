# The signed Stirling number formula for the coefficients of OEIS A196837

## Source and exact scope

[OEIS A196837](https://oeis.org/A196837) records Wolfdieter Lang’s 2011 coefficient formula for the numerator obtained on putting $\sum_{j=1}^n(1-jx)^{-1}$ over a common denominator. Use the polynomials and signed Stirling numbers
$$
P_n(x)=\sum_{j=1}^n\prod_{\substack{1\le k\le n\\k\ne j}}(1-kx),
\qquad
s_1(a,b)=[x^b]\prod_{j=0}^{a-1}(x-j).
$$
All polynomial coefficients are integers. The result verifies the stated coefficient formula.

**Theorem.** For integers $n\ge1$ and $0\le m<n$,
$$
[x^m]P_n(x)=(n-m)s_1(n+1,n+1-m).
$$

## Proof

Put $Q_n(x)=\prod_{k=1}^n(x-k)$. Differentiating by the product rule replaces one factor at a time by $1$, so
$$
Q_n'(x)=\sum_{j=1}^n\prod_{\substack{1\le k\le n\\k\ne j}}(x-k).
$$
For a polynomial $A(x)$ of degree at most $d$, reversing through degree $d$ sends $A(x)$ to $x^d A(1/x)$ and the coefficient at index $m$ to the old coefficient at index $d-m$ for $0\le m\le d$. This follows by reversing the monomials $x^a$ individually. Reversal through the sum of two degree bounds gives the product of the two individual reversals, by multiplying the powers of $x$ and substituting $1/x$. In particular, reversing $x-k$ through degree one gives $1-kx$. Each product in $Q_n'$ has $n-1$ factors, so reversing those products through degree $n-1$ and adding gives $P_n$. This includes the empty product when $n=1$. Therefore
$$
[x^m]P_n=[x^{n-1-m}]Q_n'=(n-m)[x^{n-m}]Q_n.
$$
The last equality follows by differentiating monomials. Finally $xQ_n(x)=\prod_{j=0}^n(x-j)$, so $[x^{n-m}]Q_n=[x^{n+1-m}](xQ_n)=s_1(n+1,n+1-m)$. The stated range ensures that all coefficient indices used in the reversal are nonnegative.

## Lean statements

OMA.S_oeis_a196837.main states the coefficient identity in exactly this range. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a196837/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a196837/proof.lean)
