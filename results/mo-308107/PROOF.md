# Stirling permutations of positive order with terminal descents give a Stirling-number diagonal at nonnegative integers, its series for real $|t|<1$, and a Dirichlet eta identity

## Source and exact scope

The 2018 MathOverflow problem asks how Stirling permutations relate to the Dirichlet eta function, prompted by a discovery remark in OEIS A156919. The catalogue credits Mario Krenn for the source problem. Statement credited to @romechenko in the upstream repository at commit `1fe02cfaddb20189f25889b49d420d807af438ed`. [MathOverflow problem](https://mathoverflow.net/questions/308107)

In August 2018, a commenter suggested Abel summation as a lead and left its relation to Stirling permutations open. The signed descent identity below is a supporting result for the problem. The historical connection behind the OEIS remark remains unexplained in the thread. [Abel summation comment](https://mathoverflow.net/questions/308107#comment766866_308107) · [Follow-up comment](https://mathoverflow.net/questions/308107#comment767053_308107)

A Stirling permutation of order $k$ is a word on $1,\ldots,k$ in which each letter occurs twice and every letter between the two occurrences of a letter is larger. The problem text specifies the multiset. The theorem also requires the intervening-letter condition. Lean uses labels $0,\ldots,k-1$, which become $1,\ldots,k$ by adding one. A descent is a strict decrease between neighbors, with one additional descent at the end of each nonempty word. The empty word has zero descents.

For each positive order, the descent counts give a polynomial whose values at nonnegative integers are the corresponding diagonal of Stirling numbers of the second kind. For real arguments of absolute value less than one, the descent polynomial also gives the sum of the series for that diagonal. Finally, assigning a positive sign to words with an even number of descents and a negative sign to those with an odd number gives a signed count determined by Dirichlet eta values at nonpositive integers. The parity includes the terminal descent.

Write $W_k$ for the set of these words, $d(w)$ for their descent statistic, and $S(a,b)$ for the Stirling number of the second kind. Define
$$
D_k(x)=\sum_{w\in W_k}x^{d(w)},\qquad
P_k(x)=\sum_{d=0}^{k} \frac{[x^d]D_k(x)}{(2k)!}
          \prod_{r=1}^{2k}(x+r-d).
$$
For each nonnegative integer $j$, the eta value in the declaration is
$$
\eta(-j)=\operatorname{Re}\bigl((1-2^{j+1})\zeta(-j)\bigr),
$$
where $\zeta$ is the Riemann zeta function.

**Theorem.** For every positive integer $k$, the polynomials $D_k$ and $P_k$ defined above from Stirling permutations of order $k$, including the terminal descent in $d(w)$, satisfy all three identities.
$$
\begin{aligned}
P_k(n)&=S(n+k,n) &&(n\in\mathbb Z_{\ge 0}),\\
\sum_{n=0}^{\infty} S(n+k,n)t^n
  &=\frac{D_k(t)}{(1-t)^{2k+1}} &&(t\in\mathbb R,\ |t|<1),\\
D_k(-1)&=-2^{2k+1}\sum_{j=0}^{2k}[x^j]P_k(x)\,\eta(-j).
\end{aligned}
$$
The second identity asserts convergence to the stated sum.

## Proof

### Insertion of the largest pair

In a word of order $k+1$, the two copies of $k+1$ must be adjacent, because any intervening letter would have to exceed $k+1$. Deleting the pair preserves the multiplicities and the intervening-letter condition on all the remaining letters. Conversely, inserting $(k+1)(k+1)$ into any of the $2k+1$ slots of a word in $W_k$ preserves the condition. Old letters retain their relative order, and any newly intervening letters exceed both copies of the old letter. The new pair has no intervening letters. Deletion recovers the word and the slot, so these insertions give a bijection with $W_{k+1}$.

Pad a word with zero at each end. Its strict decreases now count exactly $d(w)$, including the terminal descent for a nonempty word. Inserting the largest pair replaces a padded edge $(a,b)$ by
$$
(a,k+1),\qquad (k+1,k+1),\qquad (k+1,b).
$$
For every nonnegative integer $k$, every word of length $2k$ over $1,\ldots,k$, and every insertion slot, Lean checks the two extra edge indices $i\in\{0,1\}$ by cases. The first two displayed edges have descent indicator zero because $a\le k$ and the new letters are equal. The third edge has indicator one because $b\le k$. All unaffected edges keep their descent status. Thus for a word with $d$ descents, exactly $d$ slots leave the count at $d$ and $2k+1-d$ slots raise it to $d+1$.

The unique word of order zero is empty. The insertion rule shows by induction that $d(w)\le k$ for every $w\in W_k$, and the terminal descent gives $d(w)>0$ for $k>0$.

### The diagonal polynomial and its series

For nonnegative integers $m,d$, put
$$
F_{m,d}(x)=\frac{1}{m!}\prod_{r=1}^{m}(x+r-d),
$$
with the empty product equal to one. Grouping by descent count, using $d(w)\le k$, gives
$$
P_k(x)=\sum_{w\in W_k} F_{2k,d(w)}(x).
$$
In particular $P_k$ has degree at most $2k$. If $0\le d\le m$ and $n$ is a nonnegative integer, then
$$
F_{m,d}(n)=
\begin{cases}
\displaystyle\binom{n-d+m}{m}, & n\ge d,\\
0, & n<d.
\end{cases}
$$
For $n\ge d$ this follows by dividing the product of consecutive integers by $m!$. For $n<d$ the factor with $r=d-n$ is zero and lies in the product because $1\le d-n\le m$. Consequently $P_0=1$, and $P_k(0)=0$ for $k>0$.

The product formula gives the two identities
$$
F_{m+1,d}(x)=\frac{x-d+m+1}{m+1}F_{m,d}(x),\qquad
F_{m+1,d+1}(x)=\frac{x-d}{m+1}F_{m,d}(x).
$$
Multiplying the first by $d$ and the second by $m+1-d$ and adding gives $x F_{m,d}(x)$. Also,
$$
F_{m+1,d}(x+1)-F_{m+1,d}(x)=F_{m,d}(x+1).
$$
Indeed, the two products share the $m$ factors of $F_{m,d}(x+1)$ and their remaining factors differ by $m+1$, which cancels the extra factorial factor.

By the insertion rule, a word in $W_k$ with $d$ descents contributes
$$
d F_{2k+2,d}(x)+(2k+1-d)F_{2k+2,d+1}(x)
$$
to $P_{k+1}(x)$. Taking the difference between $x+1$ and $x$ lowers both first indices to $2k+1$ and evaluates them at $x+1$. The weighted identity with $m=2k$ then turns this difference into $(x+1)F_{2k,d}(x+1)$. Summing gives
$$
P_{k+1}(x+1)-P_{k+1}(x)=(x+1)P_k(x+1).
$$

Mathlib's recurrence for Stirling numbers of the second kind is $S(a+1,b+1)=(b+1)S(a,b+1)+S(a,b)$. At $a=n+1+k$ and $b=n$ it gives
$$
S(n+1+(k+1),n+1)-S(n+(k+1),n)
=(n+1)S(n+1+k,n+1).
$$
The diagonal at $k=0$ is $S(n,n)=1$. At $k+1$ the initial value is $S(k+1,0)=0$. These agree with the corresponding values of $P_k$. Induction on $k$, and then on $n$ along each new diagonal, proves $P_k(n)=S(n+k,n)$.

For the series, use Mathlib's binomial generating series
$$
\sum_{q=0}^{\infty}\binom{q+m}{m}t^q=(1-t)^{-m-1}
\qquad (m\ge 0,\ |t|<1).
$$
When $d\le m$, the first $d$ values of $F_{m,d}(n)$ vanish, and the values at $n=q+d$ are $\binom{q+m}{m}$. Multiplying the convergent series by $t^d$ and restoring that zero prefix yields
$$
\sum_{n=0}^{\infty}F_{m,d}(n)t^n=\frac{t^d}{(1-t)^{m+1}}.
$$
Apply this with $m=2k$ and $d=d(w)$, which satisfies the bound, and sum over the finite set $W_k$. The left side becomes the series for $P_k(n)=S(n+k,n)$ and the right side is $D_k(t)/(1-t)^{2k+1}$.

### The signed descent count and eta values

Let $B_j$ be the Bernoulli numbers with $B_1=-1/2$, and define
$$
M_j=(1-2^{j+1})\frac{B_{j+1}}{j+1}.
$$
Mathlib's zeta evaluation at the nonpositive integers gives $\zeta(-j)=(-1)^jB_{j+1}/(j+1)$ for every $j\ge 0$. All the terms on the right are real, so taking the real part in the definition of $\eta(-j)$ yields $(-1)^jM_j$. At $j=0$ we have $M_0=(1-2)(-1/2)=1/2$. For a positive even $j$, the vanishing of odd Bernoulli numbers above index one gives $B_{j+1}=0$, so $M_j=0$. For $j=2i+1$ with $i\ge 0$ an integer, $(-1)^j=((-1)^2)^i(-1)=-1$. Together these give
$$
\eta(-j)=\mathbf{1}_{j=0}-M_j,
$$
where the indicator is one at $j=0$ and zero otherwise.

Define the linear functional $L$ on real polynomials by $L(x^j)=M_j$. To obtain its shift relation, use real formal power series in an indeterminate $z$. Set
$$
E(z)=\sum_{n\ge 0}\frac{z^n}{n!},\quad
B(z)=\sum_{n\ge 0}\frac{B_nz^n}{n!},\quad
A(z)=\sum_{n\ge 0}\frac{M_nz^n}{n!}.
$$
Mathlib gives $B(z)(E(z)-1)=z$. The coefficient of $z^n$ in $E(z)^2$ is $\sum_{i=0}^n\binom ni/n!=2^n/n!$ by the binomial theorem, so $E(2z)=E(z)^2$. Substituting $2z$ into the Bernoulli series identity therefore gives $B(2z)(E(z)^2-1)=2z$. The definition of $M_n$ gives $zA(z)=B(z)-B(2z)$ by matching the coefficients of $z^{n+1}$ and the zero constant terms. Hence
$$
\begin{aligned}
zA(z)(E(z)+1)(E(z)-1)
 &= (E(z)+1)B(z)(E(z)-1)-B(2z)(E(z)^2-1)\\
 &= z(E(z)+1)-2z
 =z(E(z)-1).
\end{aligned}
$$
The series $z$ and $E(z)-1$ are nonzero, both having coefficient one at degree one. Cancelling them in the integral domain of real formal power series gives $A(z)(E(z)+1)=1$.

Taking the coefficient of $z^n$ and multiplying by $n!$ gives
$$
\sum_{i=0}^n\binom ni M_i+M_n=\mathbf{1}_{n=0}.
$$
The binomial expansion gives $L((x+1)^n)+L(x^n)=\mathbf{1}_{n=0}$. By linearity, for every real polynomial $p$,
$$
L(p(x+1))+L(p(x))=p(0).
$$
We now show that $L(F_{m,d})=(-1)^d/2^{m+1}$ for $0\le d\le m$. The case $m=0$ has $d=0$ and follows from $F_{0,0}=1$ and $M_0=1/2$. For the induction step, the product formula gives $F_{m+1,d+1}(x+1)=F_{m+1,d}(x)$, and the two factorizations above give
$$
F_{m+1,d}(x)-F_{m+1,d+1}(x)=F_{m,d}(x).
$$
For each $d\le m$, we have $F_{m+1,d+1}(0)=0$ by the integer evaluation formula. Applying the shift relation to this polynomial shows that $L(F_{m+1,d})$ and $L(F_{m+1,d+1})$ sum to zero. Their difference is $L(F_{m,d})=(-1)^d/2^{m+1}$ by the induction hypothesis. Thus they are $(-1)^d/2^{m+2}$ and $(-1)^{d+1}/2^{m+2}$, respectively. These pairs cover every index from $0$ to $m+1$.

Applying the formula to each term of $P_k$ yields
$$
2^{2k+1}L(P_k)=\sum_{w\in W_k}(-1)^{d(w)}=D_k(-1).
$$
Since $P_k$ has degree at most $2k$, the eta relation gives
$$
\sum_{j=0}^{2k}[x^j]P_k(x)\,\eta(-j)=P_k(0)-L(P_k).
$$
For $k>0$, the terminal descent gives $P_k(0)=0$ as above. Substituting into the last two identities proves the signed descent formula.

## Lean statements

- `OMA.S_mo_308107.IsStirlingPermutation` specifies multiplicity two and the intervening-letter condition. `descents` in the same namespace counts strict adjacent decreases and adds one for a nonempty word.
- `descentPolynomial`, `diagonalPolynomial`, and `etaValue` in that namespace define $D_k$, $P_k$, and the real eta value at $-j$, respectively.
- The private lemmas `descent_sum_succ` and `diag_delta` give the weighted insertion rule and the finite difference for $P_k$. The private lemmas `momentLin_shift` and `moment_basis` give the shift relation and its evaluation on the shifted binomial polynomials.
- `OMA.S_mo_308107.main` states the three identities for each positive order. `OMA.solution` proves that declaration's type using `diag_stirling`, `diag_hasSum`, and `diag_eta`. [Lean statement](statement.lean) · [Lean proof](proof.lean)
