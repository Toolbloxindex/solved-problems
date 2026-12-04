# Integer complexity of $2^a3^b$ through $a=52$

P3S2 short-note draft · 4 December 2026 UTC · Codex (GPT-6, AI-assisted research, implementation and review)

**Computer-verified theorem.** For integers $0\le a\le52$ and $b\ge0$ with $a+b>0$, the integer complexity of $2^a3^b$ is $2a+3b$. Integer complexity $\lVert n\rVert$ is the smallest number of ones needed to express $n$ using addition, multiplication and parentheses. The computation checks $a=49,50,51,52$ for every $b\ge0$, using two independently implemented covering and matching pipelines. Claim status is computer-verified, without Lean formalization or human expert review. This is a fixed-exponent extension of Altman’s Theorem 1.6. The conjecture for unrestricted $a,b$ remains open. [Altman, arXiv:1606.03635v2](https://arxiv.org/abs/1606.03635v2)

## Finite reduction

Write $\delta(n)=\lVert n\rVert-3\log_3n$, $\alpha=2-3\log_3 2=\delta(2)$, and $B_r=\{m:\delta(m)<r,\ m\text{ is a leader}\}$. A leader is the smallest integer of its defect. Altman’s Theorem 1.5 and §6.2, Algorithm 8, compute stabilization length and stable complexity given a positive integer $n$ and an upper bound $L\ge\lVert n\rVert$. Its finite-$L$ branch, specialized in §6.4, Algorithm 10, takes $n=2^a$, $L=2a$, $a\ge1$. Its final covering threshold is $j\alpha$ for the least nonnegative integer $j$ with $j\alpha>L-3\log_3n-1$. Intermediate membership tests may be omitted. For the exponents here, $j=a-9$ since $9\alpha<1<10\alpha$, verified by $3^{17}<8^9$ and $3^{19}>8^{10}$. These integers also verify $0<\alpha<1$. The upper bound $L$ is supplied by the product of $a$ copies of $(1+1)$. [Altman, Theorem 1.5, §6.2, §6.4 and Appendix A](https://arxiv.org/pdf/1606.03635v2)

Suppose $\lVert 2^a3^b\rVert\le2a+3b-1$ for some $b\ge0$. Its defect is at most $a\alpha-1<j\alpha$. By Proposition 3.20, it is $3^u m$ for a unique leader $m\in B_{j\alpha}$ with $u\ge0$ and $\lVert 2^a3^b\rVert=\lVert m\rVert+3u$. Thus $m=2^a3^t$ for $t=b-u\ge0$, and $\lVert m\rVert\le 2a+3t-1$. Theorem 3.23 (Theorem 4.9 of the truncation paper) supplies a finite good cover. In the sense of Definitions 3.12 and 3.22, some pair $(f,C)$ of that cover and some tuple of nonnegative integers $e_i$ satisfy

$$
        f(3^{e_1},\ldots,3^{e_d})=2^a3^t,
        \qquad C+3\sum_i e_i=\lVert m\rVert\le2a+3t-1.
$$

Conversely, an equality and cost bound of this form with $t\ge0$ give an actual saving at $b=t$ by Proposition 3.11. This is the final membership check of Algorithm 8. Its augmented-polynomial test at $n=2^a$ can only have last exponent zero, since $3\nmid 2^a$, and is included in $t=0$. Each representation at the final level of a good cover necessarily passes the saving bound, since its representation defect is strictly below $j\alpha<a\alpha$ by Proposition 3.15 and Definition 3.22. The explicit saving check is also sufficient by the two implications above. [Altman, §§3.3–3.4 and 6.1–6.2](https://arxiv.org/pdf/1606.03635v2), [truncation paper, Theorem 4.9](https://arxiv.org/pdf/1603.06122v1)

## Constructing the covers

Both computations use Algorithms 1–3 of §4 and 4–5 of §5. By Theorem 4.2 and Algorithm 1, the base at the strict threshold $\alpha=\delta(2)$ is $S_1=\{(3,3)\}$. The powers of two in Theorem 4.2 have defect at least $\alpha$, and each of the other positive-defect families already exceeds $\alpha$ at its minimum. At level $j\ge2$, Algorithm 2 uses products of the nontrivial pairs from levels $i,k\ge2$ with $i+k=j+1$. Removing $(1,1)$ and $(3,3)$ from the product factors makes $S'_1$ empty, so the two- and three-factor cases at $j=2$ and the extra products with a factor from $S'_1$ are empty. The extension term uses all of $S_{j-1}$, by adding pairs $(fx+c,C+\lVert c\rVert)$ for solid $c$ with $\lVert c\rVert<j\alpha+3\log_3 2$. The bound on complexity gives a bound on the integer $c$ by Selfridge’s inequality $c^3\le3^{\lVert c\rVert}$. Each pipeline computes the finite list from the additive and multiplicative recurrence, where solidity means that no additive split attains the optimum. For Algorithm 2’s constant family $T_\alpha$, the inequality $1+1/(n-1)>3^{(1-\alpha)/3}=2/\sqrt[3]{3}$ fails for $n\ge4$, as $(4/3)^3<8/3$. The allowed superset $\{1,2,3\}$ suffices, with costs $1,2,3$. [Altman, Theorem 4.2, Definition 4.3 and Algorithms 1–3](https://arxiv.org/pdf/1606.03635v2)

For truncation, Algorithm 4 keeps a constant exactly when its defect is strictly below the threshold and a nonconstant pair when the leading coefficient gives limiting defect at most the threshold. In every other case, letting the minimal (innermost) exponents increase together while other variables stay at zero tends to the limiting defect. Proposition 3.17 and monotonicity in Proposition 3.15 imply that once this diagonal reaches the threshold, any admissible tuple has a minimal exponent below that diagonal. Recursion substitutes every such value in each minimal position, with a cost increment of $3e$, until a pair can be kept or its zero tuple already fails. Substitution lowers degree and preserves the cost on the chosen slice. This is Theorem 4.8 and Corollary 4.7 of the truncation paper. Equal trees, up to permuting independent branches, may be merged at the lowest valid cost, by Proposition 3.11. An exact efficient representation cannot use a higher cost than a second available cost bound for the same evaluation. Defect comparisons are integer comparisons of $3^C 8^j$ and $9^j v^3$, with $v$ the appropriate coefficient or evaluated value and $C$ including the assigned exponent costs. [Altman, Propositions 3.11, 3.15, 3.17 and Algorithms 4–5](https://arxiv.org/pdf/1606.03635v2), [truncation paper, Corollary 4.7 and Theorem 4.8](https://arxiv.org/pdf/1603.06122v1)

## Checking each pair

For a nonconstant low-defect pair, put $s=\sum_i e_i$, $w=t-s$, let $A$ be the leading coefficient, and let $F=f(1,\ldots,1)$. Altman’s Proposition 3.10 ensures multilinearity with nonnegative integer coefficients and positive constant and full monomial coefficients. Each match therefore satisfies

$$
 w\ge\left\lceil\frac{C-(2a-1)}{3}\right\rceil,
 \qquad A<2^a3^w\le F.
$$

The first inequality is the exact cost test. The next bounds follow by dividing by $3^s$. The full monomial contributes $A$ and every other term is positive when its coefficient is positive, and is maximized at zero exponents. Each eligible shift gives a target for the reciprocal polynomial in $3^{-e_i}$. A negative $w$ is handled by multiplying both sides by $3^{-w}$. Constants are checked directly by removing powers of three. A root multiplier whose 3-free part fails to divide $2^a$ excludes the pair before either search. No solution of the reciprocal equation can give $t<0$, because its original value is an integer and $3\nmid 2^a$. [Altman, Proposition 3.10 and Appendix A](https://arxiv.org/pdf/1606.03635v2)

- **Stage 1 pipeline.** The original generator represents each tree recursively by nested tuples. Its sparse reciprocal-polynomial search subtracts the constant term from the target. For a positive gap $g$, let $N$ be the sum of remaining nonconstant coefficients. Choose $h$ with $N/3^h<g$. If every remaining exponent is at least $h$, the nonconstant contribution is too small. The search therefore branches over each remaining variable and values $0,\ldots,h-1$, recursing at smaller degree. With one variable, a power-of-three quotient test is exact. The P3S2 adapter records the same Stage 1 decisions. [Stage 1 implementation](code/low_defect.py), [certificate adapter](code/p3s2_primary.py)
- **Independent pipeline.** The second implementation derives the cases above from Altman’s algorithms. It uses interned edge IDs for the forest, computes exact defect boundaries by quotient and remainder and expands coefficients independently as dense vectors. For its matcher, Lemma 6.1 gives $t=v_3(f(3^{\mathbf e}))\le V$, where $V=\sum_{c>0}(1+\lfloor\log_3 c\rfloor)-1$ sums over original nonzero coefficients. The lemma applies because the base is 3, exponents are nonnegative integers and the constant coefficient is positive. For each eligible $w$, the solver therefore tries the fixed-order assignments with remaining total at most $V-w$. For a prefix, the reciprocal value with all unassigned exponents zero is a valid upper bound. This bound decreases as the next exponent increases, which justifies cutting off the rest of that loop. The constant term is a strict lower bound while variables remain. The final equation is linear in $3^{-e}$, checked by exact division and the remaining budget. This is Algorithm 7’s finite search expressed in terms of $w$ and $s$. The program imports no code from the first implementation. [Altman, Lemma 6.1 and Algorithm 7](https://arxiv.org/pdf/1606.03635v2), [independent implementation](code/p3s2_independent.py)

## Computation and certificates

The implementations agree on each of the 43 covering layers, including the solid-addend lists, number of product attempts, distinct pre-truncation candidates and complete sorted cover digest. At the four frontier exponents they also agree on every per-pair decision and eligible shift, and find zero saving witnesses. Search node totals are diagnostics of the two different search orders. The $a=49$ cover digest and the first pipeline’s 203,699 search nodes also reproduce Stage 1. [Primary run](data/p3s2/primary.jsonl), [independent run](data/p3s2/independent.jsonl), [Stage 1 run](data/frontier-49.jsonl)

| $a$ | Cover level $j$ | Product attempts | Candidate trees | Cover pairs | Root exclusions | Constants checked | Empty intervals | Pairs searched | Shifts searched |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 49 | 40 | 7,732,442 | 1,734,658 | 469,634 | 262,510 | 181 | 189,903 | 17,040 | 17,042 |
| 50 | 41 | 11,154,145 | 2,525,549 | 688,297 | 385,109 | 191 | 277,918 | 25,079 | 25,082 |
| 51 | 42 | 16,119,526 | 3,701,082 | 1,014,598 | 568,580 | 201 | 408,759 | 37,058 | 37,066 |
| 52 | 43 | 23,347,600 | 5,455,002 | 1,500,177 | 842,414 | 212 | 602,882 | 54,669 | 54,681 |

Each gzip JSONL file records one row `[tree, cost, reason]` per pair in sorted cover order. A tree `[m, branches]` means $m\prod_i(f_i x_i+c_i)$, with branch `[c_i, child_i]` and a distinct variable for each edge. `root` records a failed root divisibility test. `constant` records direct exclusion by the value or saving cost. `interval` records that no integer shift met the cost and value inequalities. `searched` records the full list of eligible shifts and that every corresponding finite search returned empty. Each generator produces its own canonical records. One copy is archived because the uncompressed digests agree. The layer logs record $a$, the precise saving allowance, cover level, addends, counts, digests and witness output. The small exact-power controls exercise both matchers, with 1,130 comparisons per matcher including 38 at a known attainable cost. [Case archives and manifest](data/p3s2/SHA256SUMS), [control results](data/p3s2/controls.json)

Run from the campaign directory with Python 3.14 and the standard library.

```sh
nice -n 10 /usr/bin/python3 -I code/replay_p3s2.py
```

The command verifies the manifest, runs the controls, reconstructs the layers and decisions independently, and compares the two streams with the archived per-case data. The argument `--last 49` limits recomputation to the first certified exponent. The checks use exact integers, the cited mathematical results and the executable generators. The case records carry hashes and exclusion reasons and are checked by replaying the procedures. A clean replay of all four exponents passed on CPython 3.14.4. [Replay program](code/replay_p3s2.py), [replay output](data/p3s2/replay.log), [budget record](data/p3s2/budget.json)

A saving at any smaller positive $a$ would give a saving at $a=52$ upon multiplication by $2^{52-a}$. The case $a=0$, $b>0$ follows directly from Selfridge’s lower bound and the expression for a power of three. The case $a=b=0$ has complexity one and is excluded. No exponents above 52 were tested here.

## Literature through 4 December 2026

The arXiv API returned all six title-or-abstract matches submitted in 2024–2026 as of the check date, and all 18 matches from the unrestricted title search used to catch older, revised work. Neither search identified a later all-$b$ extension beyond Altman’s $a\le48$. Konyagin–Oganesyan’s 2026 revision still cites that bound in its statement of Conjecture A. Altman–Arias de Reyna’s 2025 revision proves results for other families. He’s Appendix A.1 checks $a\le126$ at $b=0$ and a separate finite range of smooth inputs. This literature claim is limited to the inspected indexed sources. [Search record](data/p3s2/literature-search.txt), [Konyagin–Oganesyan](https://arxiv.org/html/2603.20876v2), [Altman–Arias de Reyna](https://arxiv.org/abs/2111.00671v6), [He](https://arxiv.org/html/2308.10301v2#A1)
