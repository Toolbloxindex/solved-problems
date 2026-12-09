# Exponent five for nontrivial finite transitive 5-groups of class at most nine with all derangements of order five

A nontrivial finite 5-group of class at most nine acting faithfully and transitively has exponent five if all its derangements have order five.

## Result

Let $G$ be a nontrivial finite $5$-group of nilpotency class at most nine with a faithful transitive permutation action. If every element without fixed points has order $5$, then every element has fifth power one, and $G$ has exponent $5$.

## Source and scope

Avinoam Mann and Cheryl E. Praeger posed the problem for finite transitive $p$-groups. The result covers the prime five through nilpotency class nine. The unrestricted problem for primes at least five remains open in the sources checked. [Mann and Praeger, Proposition 2 and the following problem](https://doi.org/10.1006/jabr.1996.0152), [Kourovka Notebook, Problem 15.95](https://arxiv.org/pdf/1401.0300v51#page=99).

## Proof

A maximal subgroup containing a point stabilizer contains all its conjugates, so every element outside the maximal subgroup has order five. Any nonidentity central fifth power is impossible, since an element of order greater than five fixes a point and a central element fixing one point fixes them all. The derived subgroup has class at most four, so its fifth powers form a normal subgroup, which would contain a nonidentity central fifth power if it were nontrivial. Thus the derived subgroup has exponent dividing five.

In the Lie algebra of the derived subgroup, the power identity outside the maximal subgroup gives a polynomial identity over the field of five elements. Interpolation extends the linear, cubic and quartic identities across the maximal subgroup. In the quadratic part, a linear term survives because the fifth power of a scalar equals that scalar. Polarizing the cubic coefficient forces the surviving term to vanish. It follows that fifth powers are constant on cosets of the derived subgroup and hence central. The central obstruction makes them all trivial. Sections 2 and 3 of the paper give both full proofs. The structural theorem applies to any finite 5-group of class at most nine with derived subgroup of exponent dividing five and a maximal subgroup whose complement consists of elements of order five. Its fifth-power map is constant on cosets of the derived subgroup.

## Verification

Written proofs with independent AI mathematical review and two independent Python checks of the finite-field arithmetic. Human expert review and Lean verification are pending.

## References

- Mann and Praeger, *Transitive permutation groups of minimal movement*, Proposition 2 and the following problem. [Journal article](https://doi.org/10.1006/jabr.1996.0152).
- Khukhro and Mazurov, editors, *The Kourovka Notebook*, Problem 15.95. [21st edition](https://arxiv.org/pdf/1401.0300v51#page=99).
- Khukhro, *On a connection between Hughes’ conjecture and relations in finite groups of prime exponent*, Theorem 2. [Journal article](https://www.mathnet.ru/eng/sm2462).

## Credits and license

Problem by Avinoam Mann and Cheryl E. Praeger. OpenAI Codex developed the proof, arithmetic checks and exposition. Separate Codex sessions reviewed the proof, independently checked the arithmetic and prepared the publication. Text and PDF under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
