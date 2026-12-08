# Brauer decomposition congruences and block obstructions for semiproportional irreducible characters

## Result

Let $G$ be a finite group and let $\varphi,\psi\in\operatorname{Irr}(G)$ be semiproportional. Write $\varphi(1)=tr$, $\psi(1)=ts$, $\gcd(r,s)=1$, and $\Delta=r^2+s^2$.

1. For every prime power $p^a\mid\Delta$ with $a\ge1$, the two characters share a $p$-block and $s d_{\varphi\tau}\equiv r d_{\psi\tau}\pmod{p^a}$ for every irreducible $p$-Brauer character $\tau$.
2. At every odd prime $p\mid\Delta$, the block has noncyclic defect groups. In particular a Sylow $p$-subgroup is noncyclic and $p^2\mid |G|$.
3. If $r\ne s$, the block is nonnilpotent and the group has no normal $p$-complement at any prime $p\mid\Delta$.

## Source and scope

[V. A. Belonogov, *The Kourovka Notebook*, Problem 18.20 (2014), 21st issue, p. 127](https://arxiv.org/pdf/1401.0300v51#page=127). Semiproportional characters are distinct characters whose restrictions are proportional on each of two complementary unions of conjugacy classes.

All such pairs have equal degrees if, for every prime $p\equiv1\pmod4$ dividing $|G|$, a Sylow $p$-subgroup is cyclic or $G$ has a normal $p$-complement. This includes every group whose order is divisible by no square of a prime congruent to $1$ modulo $4$. The conjecture for arbitrary finite groups remains open.

## Proof

Choose the union of conjugacy classes on which the ratio is $r/s$ to contain the identity. Orthogonality and the norm equations force the ratio on the complement to be $-s/r$. In the ring $R$ of cyclotomic integers, Bézout's identity writes the pairs of values as $(ru,su)$ on the first piece and $(sv,-rv)$ on the second, with $u,v\in R$. The norm on the identity side gives $\sum |u|^2=|G|/\Delta$, so $\Delta\mid |G|$. These identities are due to Belonogov.

For the central characters $\omega_\chi(C)=|C|\chi(g)/\chi(1)$ of a class $C$ represented by $g$, the first ratio gives equality. The second gives $r^2\omega_\varphi(C)=-s^2\omega_\psi(C)$. Integrality and coprimality put the difference in $\Delta R$. Brauer's central-character criterion puts the two characters in the same $p$-block for $p\mid\Delta$.

On $p$-regular elements, $s\varphi-r\psi$ takes values in $p^aR$ and expands in the irreducible Brauer characters with coefficients $s d_{\varphi\tau}-r d_{\psi\tau}$. Modulo a prime above $p$, these Brauer characters reduce to traces on simple modules. Such traces are independent on $p$-regular elements. The trace on an arbitrary element equals that on its $p$-regular part, since the commuting $p$-part acts unipotently on each eigenspace. A relation therefore extends to the group algebra. Its semisimple quotient is a product of full matrix algebras, where a diagonal matrix unit in one factor isolates the corresponding trace coefficient. Reduction gives divisibility by $p$ in every coefficient. Dividing and iterating gives the congruence modulo $p^a$.

For odd $p\mid\Delta$, the residues of $r$ and $s$ are nonzero and distinct. If a defect group were cyclic, Dade's theorem would put the decomposition numbers in $\{0,1\}$ (with the identity matrix for defect zero). The congruence would make both rows zero, contradicting their positive degrees. In a nilpotent block, Broué and Puig show that all character degrees are a fixed degree times powers of $p$. An unequal pair would have reduced degrees $1$ and $p^j$, contrary to $p\mid\Delta$. A normal $p$-complement makes every $p$-block nilpotent.

For unequal degrees $\Delta\ge5$ and $4\nmid\Delta$. An odd prime divisor $p$ therefore exists and satisfies $p\equiv1\pmod4$, because $r/s$ has order four modulo $p$. The cyclic Sylow or normal complement condition at this prime rules out the pair. The PDF gives the full proof, including the bound $d_{\varphi\tau}^2+d_{\psi\tau}^2\ge p^a$ whenever either entry is nonzero and $p^a\mid\Delta$.

## Verification

Written proof with independent AI review. Human specialist review and Lean kernel verification are pending. The theorem uses no census output. [Replay instructions](REPLAY.md) cover the exploratory checks.

## References

- [V. A. Belonogov (2005), Proposition 1.1, Lemma 2.1, and Theorems 2.1 and 5.1](https://doi.org/10.1007/s11202-005-0023-0)
- [I. Martin Isaacs, Definition 15.17 and Theorems 15.18 and 15.29](https://doi.org/10.1090/chel/359)
- [E. C. Dade, Theorem 1, Part 2, p. 22](https://doi.org/10.2307/1970529)
- [M. Broué and L. Puig, Theorem 1.2(2), example (1.ex.2), and proof on p. 125](https://doi.org/10.1007/BF01392547)

## Credits and license

OpenAI Codex (GPT-6, serving variant unspecified, 8 December 2026) developed the written proof and the GAP and Python checks. Gemini 4 Neon independently reviewed the argument and ran separate exact checks. OpenAI Codex prepared the preprint and website summary. The author takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
