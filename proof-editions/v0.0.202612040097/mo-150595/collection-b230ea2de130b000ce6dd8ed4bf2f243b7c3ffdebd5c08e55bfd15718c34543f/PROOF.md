# Unitary Fourier correlation bounds for $A\subseteq B$ in a finite cyclic group of order $N>0$, with strict improvement over Cauchy–Schwarz when $0<|A|<|B|$

## Source and exact scope

H. A. Helfgott’s 2013 MathOverflow problem asks for upper bounds on the $\ell^1$ norm of the product of the Fourier transforms of two nested set indicators in a finite abelian group. It also asks what the sizes of the sets must satisfy when the norm is closer to the Cauchy–Schwarz bound than to $|A|$, and for necessary and sufficient conditions for the norm to be bounded by a constant times $|A|$. The problem suggests a cyclic group of large prime order as an example. [MathOverflow problem](https://mathoverflow.net/questions/150595)

The upstream repository records the Lean statement at commit `8f600a3d734b37b0a7b6bcab7d4785da091f5631` (statement credited to @DanielSiwecki). The accompanying Lean proof credits @Toolbloxindex.

For a positive natural number $N$, use the representatives $0,\ldots,N-1$ for the cyclic group $\mathbb Z/N\mathbb Z$ and its frequencies. Equip both with counting measure. For a subset $C$, the indicator $1_C$ takes value $1$ on $C$ and $0$ elsewhere. Its Fourier transform in the unitary normalization is

$$
F_C(k)=\widehat{1_C}(k)=\frac{1}{\sqrt N}\sum_{j\in C}e^{-2\pi i jk/N}.
$$

The correlation is $\operatorname{Corr}_N(A,B)=\sum_{k=0}^{N-1}|F_A(k)F_B(k)|$, where absolute values on complex numbers denote their modulus. Inclusion $A\subseteq B$ allows equality and the empty set.

The 2013 discussion gives the conjugated Parseval pairing, which counts $|A\cap B|$ and gives the lower bound $|A|$ by the triangle inequality. In the source’s unconjugated sum, orthogonality selects pairs whose indices add to zero and gives $|A\cap(-B)|$. Both products have the same modulus at each frequency. The problem’s author also records equality with $|A|$ for $B=A$ and $B=G$. [Parseval correction](https://mathoverflow.net/questions/150595#comment386419_150595) · [Pairing identity](https://mathoverflow.net/questions/150595#comment388748_150595) · [Equality examples](https://mathoverflow.net/questions/150595#comment386251_150595)

For two nested subsets of any finite cyclic group of positive order, the smaller set’s size is a lower bound for the correlation. An upper bound comes from adding the contribution at zero frequency to the geometric mean of the two Fourier energies at the remaining frequencies. The resulting bound depends only on the two set sizes and the group order. It is at most the ordinary Cauchy–Schwarz bound, and strictly smaller when the smaller set is nonempty and the inclusion is proper.

The inequalities answer the upper-bound question for cyclic groups, including the prime orders suggested in the problem and composite orders. The theorem leaves open the problem’s further questions about what the set sizes must satisfy when the correlation is closer to $\sqrt{|A||B|}$ than to $|A|$, and when a bound by a constant times $|A|$ holds.

**Theorem.** Let $N$ be a positive natural number, and let $A$ and $B$ be subsets of $\mathbb Z/N\mathbb Z$ with $A\subseteq B$. For $a=|A|$ and $b=|B|$, define

$$
U_N(a,b)=\frac{ab}{N}+
\sqrt{\left(a-\frac{a^2}{N}\right)\left(b-\frac{b^2}{N}\right)}.
$$

Then

$$
a\leq\operatorname{Corr}_N(A,B)\leq U_N(a,b)\leq\sqrt{ab}.
$$

If $0<a<b$, then $U_N(a,b)<\sqrt{ab}$.

## Proof

### Orthogonality and the lower bound

Write $\chi(x)=e^{2\pi i x/N}$ for the standard additive character on $\mathbb Z/N\mathbb Z$. The exponential is well defined on residues, sends addition to multiplication, and has modulus one. In particular $\overline{\chi(x)}=\chi(-x)$, and the kernel of the Fourier transform is $\chi(-jk)$.

For a residue $d$, the map $k\mapsto\chi(dk)$ is an additive character. When $d=0$ it is identically one. When $d\ne 0$ its value at $1$ is $\chi(d)\ne 1$, since $e^{2\pi i d/N}=1$ only for the zero residue. The sum of a nontrivial character over a finite group is zero. Indeed, translating the summation by a group element at which the character differs from one multiplies the sum by that character value and preserves the sum because translation permutes the group. Thus

$$
\sum_{k=0}^{N-1}\chi(dk)=
\begin{cases}
N & d=0,\\
0 & d\ne 0.
\end{cases}
$$

Because $N>0$, the two normalizing factors in the product of Fourier coefficients give the denominator $N$. Expanding the coefficients, using conjugation and the character law, and interchanging finite sums gives

$$
\sum_{k=0}^{N-1} F_A(k)\overline{F_B(k)}
=\frac1N\sum_{j\in A}\sum_{\ell\in B}
\sum_{k=0}^{N-1}\chi((\ell-j)k).
$$

The inner sum contributes $N$ exactly when $\ell=j$, since both indices represent residues uniquely. Each $j\in A$ belongs to $B$ by hypothesis, so the right-hand side is $a$. Taking absolute values and applying the triangle inequality gives

$$
a\leq\sum_{k=0}^{N-1}|F_A(k)\overline{F_B(k)}|
=\operatorname{Corr}_N(A,B).
$$

Applying the same pairing identity with both sets equal to $C$ gives the Parseval identity for indicators, $\sum_{k=0}^{N-1}|F_C(k)|^2=|C|$, because each product with its conjugate is the squared modulus.

### Separating the zero frequency

At $k=0$ every exponential is one, so $F_C(0)=|C|/\sqrt N$. Removing this term from the Parseval sum leaves

$$
\sum_{k\ne 0}|F_C(k)|^2=|C|-\frac{|C|^2}{N}.
$$

The two residual sums of squares, for $C=A$ and $C=B$, are nonnegative. Cauchy–Schwarz on the nonzero frequencies bounds the square of $\sum_{k\ne 0}|F_A(k)|\,|F_B(k)|$ by their product. That sum is nonnegative, so taking square roots gives

$$
\sum_{k\ne 0}|F_A(k)|\,|F_B(k)|
\leq\sqrt{\left(a-\frac{a^2}{N}\right)\left(b-\frac{b^2}{N}\right)}.
$$

The zero frequency contributes $ab/N$. Adding it and using multiplicativity of the complex modulus yields $\operatorname{Corr}_N(A,B)\leq U_N(a,b)$.

### Comparison with the ordinary Cauchy–Schwarz bound

Since $A$ and $B$ are subsets of an $N$-element group, $0\leq a,b\leq N$. Set

$$
r=\sqrt{ab},\qquad q=\sqrt{\left(a-\frac{a^2}{N}\right)\left(b-\frac{b^2}{N}\right)}.
$$

For $0\leq x\leq N$, the quantity $x-x^2/N=x(1-x/N)$ is nonnegative, so $q^2$ equals the product under its square root. Also $r^2=ab$ and $r\leq N$ because $ab\leq N^2$. Multiplying $r\leq N$ by $r\geq 0$ and dividing by $N>0$ shows that $r-ab/N\geq0$. Expanding the squares and using $r^2=ab$ gives

$$
\left(r-\frac{ab}{N}\right)^2-q^2
=\frac{ab}{N}(a+b-2r)
=\frac{ab}{N}(\sqrt a-\sqrt b)^2,
$$

where the last equality uses $\sqrt{ab}=\sqrt a\,\sqrt b$ for nonnegative $a,b$. The result is nonnegative. Comparing the squares of the nonnegative numbers $q$ and $r-ab/N$ yields $q\leq r-ab/N$, hence $U_N(a,b)\leq\sqrt{ab}$. When $0<a<b$, the factor $ab/N$ is positive and the square is positive by strict monotonicity of the square root. The comparison is then strict.

## Lean statements

- `OMA.S_mo_150595.fourier`, `OMA.S_mo_150595.corr`, and `OMA.S_mo_150595.upper` define the normalized coefficient $F_C(k)$, the sum of product moduli $\operatorname{Corr}_N(A,B)$, and the numerical bound $U_N(a,b)$. `OMA.S_mo_150595.main` states the three weak inequalities and the conditional strict inequality for finite subsets of `Fin N`, assuming $N>0$ and $A\subseteq B$. [Lean statement](statement.lean)
- The private lemmas `fourier_kernel` and `stdChar_conj` identify the exponential kernel with the standard cyclic character and express its conjugation by negation. `sum_stdChar` transfers the sum from the chosen representatives to the residue group and applies Mathlib’s `AddChar.sum_eq_ite`. Evaluating the character at $1$ and using `ZMod.injective_stdAddChar` identifies when the character is trivial.
- The private lemmas `sum_fourier_pair` and `sum_fourier_energy` prove the conjugated pairing identity for nested sets and its Parseval specialization to one set. `corr_le_upper` separates the zero frequency and applies finite-sum Cauchy–Schwarz. `upper_estimates` proves the weak and strict comparisons of $U_N(a,b)$ with $\sqrt{ab}$ for real $a,b$ in $[0,N]$ and $N>0$.
- `OMA.solution` proves the type of `OMA.S_mo_150595.main`. It obtains the lower bound from the pairing and the triangle inequality, applies the numerical comparison using the bounds on the two cardinalities, and assembles the inequalities. [Lean proof](proof.lean)
