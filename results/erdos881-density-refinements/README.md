# Quantitative deletion from dense additive bases

## In brief

An additive basis of order $`h`$ can write every sufficiently large integer as a sum of at most $`h`$ of its elements. Erdős Problem 881 asks whether an infinite set can be deleted if we allow one extra summand, even when every infinite deletion would spoil the original coverage. [Erdős Problem 881](https://www.erdosproblems.com/881)

The proof repairs a sum whenever it uses a deleted number. For example, if 13 was deleted while 11 and 15 survive, either neighbor can replace it. Repeated replacements can be made in opposite directions to keep the total change small, and one term from a protected arithmetic progression corrects the total. A single common gap gives a cubic guarantee on the proportion that can be deleted in arbitrarily long intervals. Several allowed gaps give a positive proportion in all sufficiently long prefixes, or uniformly in all sufficiently long intervals, when the original basis has the corresponding positive lower density.

These results apply at every order under the stated density hypotheses. They also apply when sums must use exactly the specified number of terms. The general higher-order case at zero upper Banach density remains open.

## What this settles

For every $`h\ge1`$ in the exact and at-most summand conventions, the Erdős 881 density results give deletions from order-$`h`$ bases preserving order $`h+1`$ with upper Banach density above $`\delta^3/2-\varepsilon`$ for positive original upper Banach density $`\delta`$ and $`0<\varepsilon<\delta^3/2`$, or with lower density at least $`(\delta-r_3(L)/L)/(\lfloor(L-1)/2\rfloor+1)`$ for positive original lower asymptotic or lower Banach density $`\delta`$ and every $`L\ge3`$ with $`r_3(L)/L<\delta`$, with the general higher-order case at zero upper Banach density still open.

## Why it matters

Substantial advance

The earlier positive-density deletion guarantee becomes quantitative and extends to deletions that occupy a fixed positive share in every sufficiently long prefix or interval under the matching density hypothesis.

## Proof and context

The lower-density bound is $`(\delta-r_3(L)/L)/(\lfloor(L-1)/2\rfloor+1)`$ for every $`L\ge3`$ with $`r_3(L)/L<\delta`$, where $`r_3(L)`$ is the largest size of a set in a length-$`L`$ interval with no nonconstant three-term progression. The proof also gives a basis of lower Banach density $`2/3`$ for which every individual gap has a set of centers with both lower densities zero. [Full written proof](PROOF.md)

Nathanson and Sárközy preserve the original order under the stronger lower asymptotic density threshold $`1/h`$. Lee proves the exact order-two existence claim with no density assumption. Bergelson, Host and Kra supply the popular-gap estimate used here. The quantitative deletion and lower-density claims are written proofs. [Nathanson–Sárközy](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1989-67.pdf) · [Lee](https://github.com/BruceLoveLee000/erdos-lean-proofs/blob/80247e42e2e54148667da9bd5cfe6ff62e633569/ErdosProofs/Erdos881/PROOF.md) · [Bergelson–Host–Kra](https://people.math.osu.edu/bergelson.1/BHK.pdf)
