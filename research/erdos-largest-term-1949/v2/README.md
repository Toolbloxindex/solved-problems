# Exactly 398 Pairs with m < 10³⁰⁰⁰ in Erdős’s 1949 Largest-Term Problem (Computer-Assisted)

Exactly 398 ordered integer pairs (m,n) with 3 ≤ m < 10^3000 and n ≥ 1 satisfy 2(m−2)^n < (m−1)^n and Σ_{k=1}^{m−1} k^n > m^n.

The finite census covers every positive integer exponent. Whether infinitely many pairs satisfy both strict inequalities remains open. The logarithmic upper bound is equivalent to the weighted continued-fraction condition in Theorem 2, which remains open.

Mehdi-Nezhad and Rahimi proved the 50-pair prefix below 10^399 in Theorem 9 on 21 November 2026. This edition independently reproduces that result as supporting mathematics and adds 348 pairs beyond their cutoff.

Version 1 gave 130 exact pairs below 10^1000 and was released on 5 December 2026 as DOI 10.5281/zenodo.24875798. Version 2 includes all 130.

Machine-reviewed only. Theorem 1 is an exact computer-assisted census with independent row-level reproduction. Theorem 2 is a written derivation independently machine-reviewed. Human expert and Lean kernel verification remain pending.

OpenAI Codex (GPT-6 family) developed the mathematical reduction, software and exposition. A separate Codex session checked the sources, reviewed the proofs and wrote an independent verifier on 5 December 2026 UTC. Codex prepared this release and replayed the exact computation. Tomás Correia takes responsibility for the content as published.

[PDF](erdos-largest-term-1949.pdf) · [DOI](https://doi.org/10.5281/zenodo.24876493) · [Research page](https://www.tomdco.com/research/erdos-largest-term-1949) · [Replay](replay.sh)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Exact statements

**Theorem 1 (exact computation).** There are exactly **398** ordered pairs of integers $(m,n)$ with $`3\le m<10^{3000}`$, $n\ge1$,

```math
2(m-2)^n<(m-1)^n,\qquad \sum_{k=1}^{m-1} k^n>m^n. \tag{1}
```

The nested exact counts are 50 for $`m<10^{399}`$ and 130 for $`m<10^{1000}`$. Thus 268 pairs have $`10^{1000}\le m<10^{3000}`$. The theorem uses both strict inequalities and places the cutoff only on $m$.

**Theorem 2 (multiplicity and the logarithmic bound).** Let $`p_j/q_j=[0;a_1,\ldots,a_j]`$ be the regular convergents of $L=\log 2$, starting at $`p_0/q_0=0/1`$. Let $J$ consist of even $j$ with positive even $`p_j`$ and odd $`q_j`$. For $j\in J$, $`q_j\ge10^6`$, the number of positive odd $t$ giving a solution via $`(m,n)=((tq_j+3)/2,tp_j/2)`$ is

```math
C\sqrt{a_{j+1}}+E_j,\qquad |E_j|<4,\qquad
 C=\tfrac12\left(\sqrt{L/3}-\sqrt{4L(25/12-3L)}\right)>0. \tag{2}
```

Write $N(X)$ for the number of pairs satisfying (1) with $m\le X$. Then

```math
N(X)=O(\log X)\quad\Longleftrightarrow\quad
 \sum_{\substack{j\in J\\q_j\le Q}}\sqrt{a_{j+1}}=O(\log Q). \tag{3}
```

The same equivalence holds for the count of distinct $m\le X$ with a witness $n$ when the second inequality is weak, which is the form considered by Best and te Riele. Their argument for Theorem 7 counts reduced convergents and leaves their multiplicities uncontrolled. Equation (3) supplies the condition those multiplicities must satisfy. The condition and the infinitude question remain unresolved here.

## References

- [Paul Erdős, Advanced Problem 4347, American Mathematical Monthly 56 (1949), p. 343](https://doi.org/10.2307/2306056)
- [Jan van de Lune, On a conjecture of Erdős I, ZW 54/75 (1975)](https://ir.cwi.nl/pub/6891)
- [Jan van de Lune and H. J. J. te Riele, On a conjecture of Erdős II, ZW 56/75 (1975)](https://ir.cwi.nl/pub/6889)
- [M. R. Best and H. J. J. te Riele, On a conjecture of Erdős concerning sums of powers of integers, NW 23/76 (1976), Theorem 7](https://ir.cwi.nl/pub/9046/9046D.pdf#page=16)
- [Richard K. Guy, Unsolved Problems in Number Theory, 2nd edition (1994), D7](https://doi.org/10.1007/978-1-4899-3585-4)
- [Elham Mehdi-Nezhad and Amir M. Rahimi, A two-sided continued-fraction criterion for the Erdős–Moser equation and Erdős’s 1949 problem, arXiv:2611.28637v1 (2026), Theorem 9](https://arxiv.org/html/2611.28637v1#Thmtheorem9)
- [Elham Mehdi-Nezhad and Amir M. Rahimi, Uniform estimates for the Erdős–Moser equation and its analogue in arithmetic progressions, arXiv:2610.39315v2 (2026), Theorems 5.5 and 6.6](https://arxiv.org/html/2610.39315v2)
- [Kevin O’Bryant, The sequence of fractional parts of roots, Acta Arithmetica 169 (2015), §6](https://doi.org/10.4064/aa169-4-4)
