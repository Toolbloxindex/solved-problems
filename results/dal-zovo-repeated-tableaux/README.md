# The principal coefficient for repeated-cell strip tableaux

Formal verification of a previously obtainable coefficient. 30 November 2026.

**Credit** · Toolbloxindex lab (AI-assisted; Codex/GPT and Claude). The proof development and this note were AI-assisted.

## In brief

In §4 of *On certain combinatorial expressions of TASEP transition probabilities*, Lorenzo Vito Dal Zovo asks for explicit counts for the exponential generating functions of repeated-cell tableaux and asks whether known recurrences and asymptotics extend to these counts. We take one fixed strip, with $`r\ge 1`$ rows and $`N+1`$ cells per row for $`N\ge 0`$, and determine the dominant coefficient of the **ordinary** generating series for the same counts. In the printed coordinate convention the cells are $`(i,j-i)`$ with $`0\le i<r`$ and $`0\le j\le N`$, up to translation. An onto word visits every cell, and every occurrence of a smaller cell precedes every occurrence of a strictly larger cell in the product order. [Dal Zovo, equations (2) and (4)–(6) and §4](https://arxiv.org/html/2605.29520v1)

Let $`a_n`$ count these words of length $`n`$, write $`G(z)=\sum_{n\ge0}a_nz^n`$, and put $`K=rN`$. The pole at $`z=1/r`$ has order $`K+1`$. The principal coefficient, normalized using $`1-rz`$, is

$$
\left[(1-rz)^{K+1}G(z)\right]_{z=1/r}
= \frac{K!}{r^K}\prod_{i=0}^{r-1}\frac{i!}{(N+i)!}.
$$

For two rows of two cells the pole has order three and this coefficient is $`1/4`$.

## What this settles

Lean verifies the pole order and the explicit principal coefficient for every printed strip with $`r\ge 1`$ and $`N\ge 0`$. The transfer to an asymptotic equivalent for $`a_n`$ remains outside this formalization.

## Why it matters

Focused contribution

The formal proof checks the rectangular hook product and its normalization for the literal word count from the paper.

## Prior work

**Melody Chan and Nathan Pflueger** already give an exact enumeration of the same words through their skew Grothendieck expansion. Send each cell to its set of occurrence positions to obtain a standard set-valued tableau. After translating the strip, its shape is $`\lambda/\mu`$ with $`\lambda_i=N+r+1-i`$ and $`\mu_i=r-i`$ for $`1\le i\le r`$. The coefficient of the squarefree monomial $`x_1\cdots x_n`$ in their expansion gives $`a_n`$ after removing the sign $`(-1)^{n-|\lambda/\mu|}`$. For the disconnected case $`N=0`$, the skew Grothendieck polynomial factors over the singleton cells. [Chan–Pflueger, Theorem 1.1 and Definitions 2.3–2.4](https://arxiv.org/abs/1909.12833)

The constant appears to follow from this exact enumeration. An explicit extraction uses Matsumura’s equivalent skew determinant. At $`\beta=1`$, exponential specialization gives entry $`[u^a](1+u^{-1})^{i-j-1}e^{(1+u)t}`$, expanded at infinity, with $`a=\lambda_i-\mu_j-i+j`$. Its $`e^t`$ part has degree $`N-i+j`$ and leading coefficient $`1/(N-i+j)!`$, with negative degrees contributing zero. The top exponential of the determinant consequently gives $`e^{rt}t^K`$ with coefficient $`\det[1/(N-i+j)!]`$. The ordinary series of the counts arising from $`e^{rt}t^K`$ is $`K!z^K/(1-rz)^{K+1}`$, giving the factor $`K!/r^K`$ at the pole. [Matsumura, Theorem 4.7](https://arxiv.org/abs/1701.03561) · [Earlier written edition, derivation and prior-work comparison](https://github.com/Toolbloxindex/solved-problems/blob/v1.78.0/results/dal-zovo-repeated-tableaux/PRIOR-FORMULAS.md)

## Lean proof and replay

Deleting the last letter either keeps the support or deletes a maximal cell. At the top pole only deletions retaining frontier size $`r`$ contribute down to the $`r`$-cell antichain, whose principal coefficient is one. Those full-width supports correspond to partitions inside the $`r\times N`$ rectangle. Each retained deletion gives a factor $`1/r`$. The number of deletion histories is $`K!`$ times the reciprocal-factorial determinant. On multiplying each column by its node factorial, the entries become falling factorials. Their monic basis gives the Vandermonde determinant, which evaluates to the displayed product for the rectangle. [Pole order](StripDeletion.lean) · [Deletion count](TopDeletionCount.lean) · [Determinant evaluation](HookEvaluation.lean)

The declaration `RepeatedTableaux.Strip.literal_rectangular_hook` takes the ordinary series of actual onto fillings and gives the regular rational value of the series after multiplication by $`(1-rz)^{K+1}`$. Its witness has denominator nonzero at $`1/r`$. The replay separately checks the pole order and type-checks a rooted restatement of the coefficient theorem. It checks all 19 modules with warnings treated as errors and accepts only `propext`, `Classical.choice`, and `Quot.sound` in the audit. [Literal theorem](PrintedHook.lean) · [Replay](replay_hook.sh)

With Git, Bash and Elan installed, run the following from this result directory. Use Lean **4.33.1** and Mathlib **`0df444a360eaa60ab8c11dca51a86af692955474`**. The first four commands prepare a separate Mathlib checkout and its cached dependencies.

```sh
elan toolchain install leanprover/lean4:v4.33.1
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4-dal-zovo
git -C ../mathlib4-dal-zovo checkout 0df444a360eaa60ab8c11dca51a86af692955474
(cd ../mathlib4-dal-zovo && lake exe cache get)
MATHLIB_DIR=../mathlib4-dal-zovo bash replay_hook.sh
```

The last line of the replay output is `PASS`. Lean sources are provided under the repository’s [MIT license](../../LICENSE).
