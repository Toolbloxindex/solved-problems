# A bound-five continued fraction for every denominator on the exponent-45 ray

**Claim status:** exact computer-checked seed and an algebraic proof of the infinite implication; machine-reviewed only, not human-refereed or Lean-checked. Internal stage-1 artifact, 2026-12-05. This settles the exponent-45 item of Tyler B. Hughes, *Zaremba’s Conjecture at Bound 5 for Powers of 7 through Odd Part 41 and Exponents 43 and 86*, Edition 3 (2026-11-29), [Conjecture 5(2)](https://mathdiscoveries.org/results/zaremba-powers-of-7), not the conjecture for all powers of seven.

**Theorem.** For every integer $j\ge0$, there is a reduced fraction $A_j/7^{45\cdot2^j}$ in $(0,1)$ whose canonical simple continued fraction has at least two partial quotients, all in $\{1,2,3,4,5\}$, with first and last in $\{2,3,4\}$. One can take

$$A_0=22416077890849759739015837091772759830.$$

**Seed certificate.** The canonical word for $A_0/Q_0$, $Q_0=7^{45}=107006904423598033356356300384937784807$, has 109 digits, starts with 4, and ends with 3. In the block below each character is one partial quotient, and line breaks are for display only.

```text
4132211312112115311224222113511211213112231414414421215
511122151122122121111331432123511211154111315121311113
```

Set $M(x)=\begin{pmatrix}x&1\\1&0\end{pmatrix}$. The product for this explicit word has first column $(Q_0,A_0)^{\mathsf T}$ (exact integer multiplication); a separate Euclidean calculation on $(Q_0,A_0)$ returns the displayed word and gcd 1. A positive word ending in at least 2 is canonical; $M(d_1)\cdots M(d_L)$ has first column proportional to $(1,[0;d_1,\ldots,d_L])^{\mathsf T}$ by the continued-fraction recursion, and its determinant is $(-1)^L$, so the column is primitive. Either check suffices for the seed.

**Infinite step.** Use the classical one-fold with the S1 endpoint condition, as in Elias Dubno ([2024](https://doi.org/10.1080/00029890.2024.2323902), §3) and Hughes (Lemma 3(1) and Proposition 4(1)); the needed case has the following direct proof. Write the current word as $(u,x)$, with $u$ nonempty. Let $B=M(u_1)\cdots M(u_{L-1})$, $W=B M(x)=\begin{pmatrix}Q&R\\A&P\end{pmatrix}$, and let $u^{\mathrm{rev}}$ be the reverse of $u$. The folded word is

$$(u,x+1,x-1,u^{\mathrm{rev}}).$$

It has length $2L$; both its ends equal the original first digit. Since $2\le x\le4$, both new digits are in $[1,5]$. The identity

$$M(x+1)M(x-1)=M(x)\begin{pmatrix}1&-1\\1&0\end{pmatrix}M(x)$$

and symmetry of each digit matrix show that the folded product is $W\begin{pmatrix}1&-1\\1&0\end{pmatrix}W^{\mathsf T}$. Its first column is exactly $(Q^2,AQ+QP-RA)^{\mathsf T}=(Q^2,AQ+(-1)^L)^{\mathsf T}$. It is primitive since the folded product is unimodular. Thus the word stays canonical with the required bounds, and the denominator squares each time. This proves the theorem by induction. In numerator form, $Q_{j+1}=Q_j^2$, $A_1=A_0Q_0-1$, and $A_{j+1}=A_jQ_j+1$ for $j\ge1$.

**Verification.** Run `nice -n 10 python3 code/verify.py` from the campaign directory. The input is [`data/witnesses.json`](data/witnesses.json); the script independently replays Euclid and generic matrix products for the seed and first two folds (exponents 45, 90, 180), and includes a known control (41, 82, 164) and negative controls. This is a positive witness, not an exhaustive classification. See [`REPORT.md`](REPORT.md) for discovery and timings and [`LITERATURE.md`](LITERATURE.md) for the novelty check.

**AI disclosure.** Stage-1 literature triage, search, code, proof reconstruction and exposition were carried out using OpenAI Responses API (`gpt-6.2-sol`, high, as assigned); the seed and finite checks used exact integer arithmetic. The general fold is prior mathematics, not an original recursion. No independent human or Lean review has been performed for this contribution.
