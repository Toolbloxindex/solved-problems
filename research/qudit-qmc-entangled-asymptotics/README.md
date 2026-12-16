# Path-Joined Invariant States and Short-Walk Partitions for SU(d) Quantum Max-Cut

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25267686](https://doi.org/10.5281/zenodo.25267686); concept DOI [10.5281/zenodo.25267685](https://doi.org/10.5281/zenodo.25267685))
**Canonical research page:** [www.tomdco.com/research/qudit-qmc-entangled-asymptotics](https://www.tomdco.com/research/qudit-qmc-entangled-asymptotics)

## Summary

Establishes substantially stronger finite-dimension and asymptotic polynomial-time approximation guarantees for $\mathrm{SU}(d)$ Quantum Max-Cut (weighted antisymmetric projectors $(I - S_{ij})/2$ on $(\mathbb{C}^d)^{\otimes n}$):

- **Path-joined invariant filter & high-edge rounding ($d \ge 4$):** joining independent $\mathrm{SU}(d)$-invariant path blocks via the normalized nonunitary positive filter $(I - t S_{ac})(\rho_A \otimes \rho_D)(I - t S_{ac})/Z$ at $t = 1/2$, together with short-cycle two-row subset-kernel witnesses and a high-edge rounding branch above threshold $(b+3)/(b+4)$, achieves deterministic general-graph ratios $633/940 > 0.67340$ ($d = 4$, $+0.01561$), $6537/10315 > 0.63373$ ($d = 5$, $+0.01484$), and $472427/776490 > 0.60841$ ($d = 6$, $+0.01266$), deterministic explicit bipartite ratios $51/74 > 0.68918$, $61/95 > 0.64210$, and $19373/31590 > 0.61326$, and improvements across $7 \le d \le 50$.
- **Asymptotic large-$d$ breakthrough $\frac{1}{2} + \Omega((\log\log d)/\log d)$:** transferring the Caputo-Liggett-Richthammer octopus inequality to the sign-twisted permutation representation yields stationary short-walk loss bounds $\sum \pi_i Q_{ik} e_{ik} \le (2t - 1)x$; combined with capped-support weights and deterministic height-sliced correlated ticket partitioning, this quadratically widens the asymptotic surplus from $\Omega((\log\log d/\log d)^2)$ to $\Omega((\log\log d)/\log d)$ across general, triangle-free, and bipartite graphs. A self-contained forward-backward Hilbert-martingale proof of the same asymptotic order is also given.
- **Qutrits ($d = 3$) & exact affine limitation:** combining $2$-matchings (with exact fraction-free Schur verification of all $325$ height-3 blossom forms across $124$ reduced graphs), high-edge $P_4$-free rounding, and dual-endpoint commuting transverse rotations yields deterministic explicit bipartite ratio $361/500 = 0.722$ ($+0.00771$ over $5/7$), randomized triangle-free ratio $33697/50000 = 0.67394$, and general ratio $33683/50000 = 0.67366$, alongside an exact obstruction proving the current affine comparison cannot reach $0.677$.

## Files

- `paper.pdf`: Compiled 14-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_qudit_qmc.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `dd1e8a6c72edb68815dbc478a8222d77b0331cfa4d906459d5191ff78459702e`; `289,898` exact checks, `0` failures, `6.02s`, peak RSS `21.3 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_qudit_qmc.py
python3 -I -B -O verify_qudit_qmc.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
