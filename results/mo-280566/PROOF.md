# Euler’s congruence modulo powers of two

## Source and exact scope

Elden Elmanto’s MathOverflow problem asks for periodicity isomorphisms in étale cohomology under shifts of the tensor twist at the prime $2$. It describes the odd-prime period $(\ell-1)\ell^{\nu-1}$ for coefficients $\mu_{\ell^\nu}^{\otimes i}$ over fields of characteristic different from $\ell$, where $\mu_{\ell^\nu}$ is the group of $\ell^\nu$-th roots of unity. [MathOverflow problem](https://mathoverflow.net/questions/280566)

For $\nu\ge 1$ and a field $k$ of characteristic different from $2$, the Galois group of $k(\mu_{2^\nu})/k$ embeds in the units modulo $2^\nu$ through its action by exponentiation on the roots. The Galois group can be cyclic even for $\nu\ge 3$. For example, $\mathbb C$ has characteristic zero and contains all these roots, so the extension has degree one and the Galois group is trivial.

The Lean theorem is a supporting result that supplies an exponent bound for this action. Modulo any positive power of two, raising an invertible residue to half the modulus gives $1$. The Lean statement submitted by @Genbox comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

**Theorem.** For all $a,\nu\in\mathbb{N}$ with $\nu\ge 1$ and $\gcd(a,2^\nu)=1$,
$$
a^{2^{\nu-1}}\equiv 1\pmod{2^\nu}.
$$

## Proof

Fix $a,\nu\in\mathbb{N}$ and assume $\nu\ge 1$ and $\gcd(a,2^\nu)=1$. Euler’s totient $\varphi(m)$ counts the residue classes modulo $m$ that are coprime to $m$. The prime-power totient formula gives $\varphi(p^r)=p^{r-1}(p-1)$ for a prime $p$ and $r\ge 1$. Indeed, among the $p^r$ representatives from $0$ to $p^r-1$, the ones that fail to be coprime to $p^r$ are exactly the $p^{r-1}$ multiples of $p$. Lean uses this formula with the primality of $2$ and the hypothesis $\nu\ge 1$. Since $2-1=1$, the formula simplifies to
$$
\varphi(2^\nu)=2^{\nu-1}.
$$

Euler’s theorem gives $a^{\varphi(m)}\equiv 1\pmod m$ if $a$ is coprime to $m$. Here $m=2^\nu\ge 2$, and the coprimality hypothesis makes the residue class of $a$ a unit. The unit group has $\varphi(m)$ elements, so the order of this class divides $\varphi(m)$ by Lagrange’s theorem. The Lean proof rewrites the target exponent $2^{\nu-1}$ as $\varphi(2^\nu)$ and applies Euler’s theorem with the given coprimality hypothesis.

## Lean statements

- `OMA.S_mo_280566.main` states the congruence for every natural number $a$ coprime to $2^\nu$ and every natural number $\nu\ge 1$. [Lean statement](statement.lean)
- `OMA.solution` proves that declaration’s type using `Nat.totient_prime_pow` with `Nat.prime_two`, simplification of the totient formula, and Euler’s theorem `Nat.ModEq.pow_totient`. [Lean proof](proof.lean)
