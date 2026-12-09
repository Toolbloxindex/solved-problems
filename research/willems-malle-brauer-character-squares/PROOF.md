# Brauer degree-square bounds for finite groups at three and faithful defining-characteristic sectors: a computer-assisted proof

## Result

**Theorem 1.** If $G$ is a finite group, then $\sum_{\varphi\in\operatorname{IBr}_3(G)}\varphi(1)^2\ge |G|_{3'}$.

**Theorem 2.** Let $p$ be a prime and $G$ a finite quasi-simple group whose simple quotient is of Lie type in characteristic $p$. If $Z(G)$ has order coprime to $p$, then for every faithful ordinary irreducible character $\theta$ of $Z(G)$,
$$
\sum_{\varphi\in\operatorname{IBr}_p(G\mid\theta)}\varphi(1)^2\ge |G/Z(G)|_{p'} .
$$
Here $\operatorname{IBr}_p(G)$ is the set of irreducible Brauer characters in characteristic $p$, the vertical bar selects characters with the indicated central character, and the subscript $p'$ denotes the factor prime to $p$.

## Source and scope

Wolfgang Willems posed the global conjecture. The Kourovka Notebook records it as Problem 21.91. Tong-Viet proved the fixed-prime reduction and Malle proved the global bound at two. The two theorems above cover the global bound at three and the faithful defining-characteristic cases. The general alternating-cover case at primes at least five remains open in the literature checked. [Original conjecture and prior result](https://arxiv.org/pdf/1401.0300v51#page=193)

## Proof

The defining-characteristic proof starts with a small irreducible representation affording the inverse of the required central character. Subtract its highest weight from the Steinberg highest weight. The resulting dominant weight is restricted, so its representation remains irreducible on the finite group, and it has the required central character. The tensor product contains the Steinberg module as a composition factor. If the number of positive roots is $N$ and the small degree is at most $M$, the complementary degree is at least $q^N/M$, where $q$ is the field parameter. Fundamental weights supply the small degrees in the remaining classical families. Their bounds make this single degree square larger than the prime-to-characteristic part of the order of the simple quotient. Malle's earlier cases and the small derived-group checks complete this part.

For alternating groups and their double covers, fix characteristic three and write $S(X)$ for the sum of squared simple degrees in the chosen central sector. When $X\le Y$ and the centre used for the sector is common, the inclusion of sector algebras shows $S(X)\le S(Y)$: intersecting the larger radical with the smaller algebra gives a nilpotent ideal, and it lies in the smaller radical. Coinduction gives $S(Y)\le [Y:X]^2S(X)$ by assigning each larger simple to a simple quotient of its restriction and summing the squares of the assigned dimensions.

Ordinary staircase cores and strict spin bar cores have defect zero, so their degrees survive reduction. The hook and bar formulas give the degree at each core size. Subgroup comparison transfers those bounds to nearby sizes, and their logarithmic estimates are positive beyond the explicit cutoffs. The finite computation checks the small alternating tables, the intermediate integer comparisons and 689 endpoint comparisons. Three explicit spin witnesses cover four small degrees missed by the core-only search. Combining this with the defining-characteristic theorem, Malle's cross-characteristic cases and Tong-Viet's sporadic cases proves the quasi-simple inequality at three. Tong-Viet's reduction gives the global bound at three. The paper gives the full calculations, the finite input ranges and the proof of the reduction.

## Verification

GAP 4.15.1 with CTblLib 1.3.11 and SpinSym 1.6.0 reproduced the character-table output. CPython 3.14.4 and an independent implementation checked the exact integer bridge. Use the replay archive linked above for the programs, data and checksums. Computer-assisted proof with independent AI mathematical review and exact arithmetic replay. Human specialist review and Lean kernel verification are pending.

## References

- [Khukhro and Mazurov (eds.), Kourovka Notebook, Problem 21.91, p. 193](https://arxiv.org/pdf/1401.0300v51#page=193)
- [Willems (2005), §1, equation (3), and Example 2.3(a)](https://doi.org/10.1090/S0002-9947-04-03561-5)
- [Tong-Viet (2020), Propositions 1.1 and 2.1](https://doi.org/10.1016/j.jalgebra.2020.01.008)
- [Malle (2021), Conjectures 1 and 3, Theorems 2 and 4.3, and §§3 and 5](https://arxiv.org/pdf/2012.08765v1#page=1)
- [Steinberg (2016), §13, Theorem 43](https://doi.org/10.1090/ULECT/066)
- [Fayers and Morotti (2023), §2.4, Proposition 3.2(3), and the paragraph after Conjecture 3.7](https://doi.org/10.1090/ert/654)

## Credits and license

OpenAI Codex (GPT-6, 9 December 2026) developed and drafted the arguments and implemented the finite computations. A separate Codex session reviewed the proof and replayed the finite checks with independently written code. A third Codex session prepared the paper and website edition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
