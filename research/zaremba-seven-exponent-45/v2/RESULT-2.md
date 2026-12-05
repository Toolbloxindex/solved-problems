# Bound-five continued fractions on the exponent-43 and exponent-45 rays

**Proposed internal version 2 (2026-12-05).** Extends Tomás Correia's [version 1](https://doi.org/10.5281/zenodo.24866259) (2026-12-05), which proved the exponent-45 ray. This version adds the entire exponent-43 ray and retains the exact exponent-45 theorem. The finite witnesses were checked by exact arithmetic, and both infinite existence claims are also proved in a standalone Lean file. Machine-reviewed only; no human referee. No publication was made in stage 2.

**Theorem.** For each $c\in\{43,45\}$ and every integer $j\ge0$, there is a reduced fraction $A_{c,j}/7^{c\cdot2^j}$ in $(0,1)$ whose canonical simple continued fraction has at least two partial quotients, all in $\{1,2,3,4,5\}$, with first and last in $\{2,3,4\}$ (shape S1).

## Seeds

For $c=43$, take $A_{43,0}=686910449675497095171700293519969190$. The denominator is $2183814375991796599109312252753832343=7^{43}$. The length is 100 and the endpoints are $(3,3)$. Each character is one quotient; line breaks are for display only.

```text
35112112442111111521131131311212515111452512451114
24311141121114152241121112412222114251133341111343
```

For $c=45$, take $A_{45,0}=22416077890849759739015837091772759830$. The denominator is $107006904423598033356356300384937784807=7^{45}$. The length is 109 and the endpoints are $(4,3)$. This is the version-1 seed, reproduced here unchanged.

```text
4132211312112115311224222113511211213112231414414421215
511122151122122121111331432123511211154111315121311113
```

The displayed numerators and denominators are obtained by bottom-up rational evaluation of the digits and independently yield exactly the displayed words by quotient–remainder Euclid. A positive word ending in at least 2 is canonical. The product of its matrices $M(d)=\begin{pmatrix}d&1\\1&0\end{pmatrix}$ has first column $(Q,A)^\mathsf{T}$ by the continued-fraction recursion. Its determinant is $\pm1$, so the column is primitive.

## Folding

Write the current word as $(u,x)$, where $u$ is nonempty, and let $W=M(u_1)\cdots M(u_{L-1})M(x)=\begin{pmatrix}Q&R\\A&P\end{pmatrix}$. The one-fold word is $(u,x+1,x-1,u^{\mathrm{rev}})$. Because $2\le x\le4$ and the first digit is in $[2,4]$, the new word is positive with all digits in $[1,5]$, length $2L$, and both ends equal to the original first digit. In particular the word is canonical, with no end normalization.

By multiplication,

$$M(x+1)M(x-1)=M(x)\begin{pmatrix}1&-1\\1&0\end{pmatrix}M(x).$$

The digit matrices are symmetric. The folded product is therefore $W\begin{pmatrix}1&-1\\1&0\end{pmatrix}W^\mathsf{T}$, with first column

$$(Q^2,AQ+QP-RA)^\mathsf{T}=(Q^2,AQ+(-1)^L)^\mathsf{T}.$$

It is unimodular, so the denominator is exactly $Q^2$. The first digit is at least 2, so the value is in $(0,1)$. Induction gives the stated exponent and S1 shape for all $j$. All new numerators on the 43 ray obey $A_{43,j+1}=A_{43,j}7^{43\cdot2^j}+1$ since the seed and all later words have even length; on the 45 ray the first sign is minus and subsequent signs are plus. This is the classical one-fold with Dubno's endpoint condition, not a new fold: see Elias Dubno, [§3, Theorem 8 and after Definition 10](https://doi.org/10.1080/00029890.2024.2323902) and Tyler B. Hughes, [Lemma 3(1) and Proposition 4(1)](https://mathdiscoveries.org/results/zaremba-powers-of-7).

## Scope and verification

Hughes, *Zaremba’s Conjecture at Bound 5 for Powers of 7 through Odd Part 41 and Exponents 43 and 86*, Edition 3 (2026-11-29), [Conjecture 5(1)](https://mathdiscoveries.org/static/papers/zaremba-powers-of-7/2026-11-29-v3/zaremba-powers-of-7-2026-11-29-v3-paper.pdf), specifically asks for an S1 seed at 43. Its Theorem 1 already gives ordinary bound-five witnesses at 43 and 86; new denominator coverage on this ray starts at 172 and proceeds by doubling. The $c=45$ theorem answers the bound-five exponent-45 item of Conjecture 5(2); it does not settle either lower-bound task in that item. Combined with Hughes's Theorem 1 this gives bound five for every exponent with odd part at most 45, thus for all $1\le n\le46$. This makes no assertion of optimality of five and does not resolve $n=47$ or Conjecture 5(3), the bound-five problem for all powers of seven. Shulga's [radical bound, Theorem 1.2](https://doi.org/10.1112/blms.13087), remains the all-exponent comparison (bound six).

From the campaign directory run `nice -n 10 python3 code/verify-stage2.py`. It reads these literal digit blocks, replays both seeds and six folds per ray using two exact arithmetic paths, and checks the signs and endpoints. The standalone [Lean proof](lean/SevenRays.lean) (`ray43`, `ray45`) checks the entire inductive existence theorem, including the reducedness and canonical Euclidean digits. From the campaign root run `(cd lean && nice -n 10 lean SevenRays.lean)` with the pinned Lean toolchain (no Mathlib); with an off-PATH Elan use `"$HOME/.elan/bin/lean"` in place of `lean`. The signed-numerator formula above has the displayed algebraic proof and finite checks, but is not an additional Lean claim. See [STAGE-2.md](STAGE-2.md) for discovery and verification evidence; finite fold tests are not an induction proof.

**AI disclosure.** OpenAI Responses API, `gpt-6.2-sol` high (assigned provenance), assisted search, source triage, Lean formalization, verification code and exposition. No new independent agent or human review in this stage; version 1 alone has an earlier independent AI review. No external contact.
