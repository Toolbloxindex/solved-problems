# Exact maximum joint Shannon entropy at every nonlocal even-party MABK score

For every even number of parties $N \ge 2$ and every nonlocal score $s \in (1, 2^{(N-1)/2}]$ of the normalized Mermin-Ardehali-Belinskii-Klyshko (MABK) Bell inequality, this formalization proves the exact quantum parity-score boundary $-F(-\gamma) \le \langle M_N \rangle \le F(\gamma)$ over all finite-dimensional tensor-product quantum strategies and resolves Conjectures 1 and 2 of Wooltorton, Brown, and Colbeck (*Quantum* **9**, 2025, 1930; `arXiv:2308.07030`): the exact maximum score compatible with uniform outputs at input $0^N$ is $m_N^* = F(0) = S H(\pi / (4(N+1)))$, and the maximum joint Shannon entropy at input $0^N$ equals $N$ bits on $(1, m_N^*]$ and $(N - 1) + H_{\mathrm{bin}}((1 - \sin(N \varphi_s))/2)$ on $(m_N^*, S]$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25019050](https://doi.org/10.5281/zenodo.25019050) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/wooltorton-brown-colbeck-mabk-randomness/verify/lean4) · [MIT license](LICENSE)

## Statements

For an arbitrary finite-dimensional $N$-party tensor-product quantum strategy `S : QuantumStrategy N` with binary inputs/outputs, `S.parityExp` is the all-zero parity expectation $\gamma = \langle A_0 \rangle$, `S.mabkScore` is the normalized MABK score $\langle M_N \rangle$, and `jointEntropy N (S.prob (fun _ => false))` is the joint Shannon entropy in bits at input $0^N$.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `wooltorton_theorem1_parity_boundary` | Exact parity-score boundary $-F(-\gamma) \le \langle M_N \rangle \le F(\gamma)$ for all even $N \ge 2$ and all finite-dimensional quantum strategies, with pure projective $N$-qubit upper-boundary attainment, full region attainment, strict concavity and exact derivative of $F$, global maximum $S = 2^{(N-1)/2}$, and exact shifted torus norm duality. |
| `wooltorton_conjecture1_uniform_threshold` | Wooltorton-Brown-Colbeck Conjecture 1: $1 < m_N^* < S$, $m_N^* = F(0) = S H(\pi / (4(N+1)))$, $\langle M_N \rangle \le m_N^*$ for every uniform-output or zero-parity quantum strategy, and exact projective $N$-qubit attainment. |
| `wooltorton_conjecture2_plateau` | Wooltorton-Brown-Colbeck Conjecture 2 on $(1, m_N^*]$: joint entropy at input $0^N$ is at most $N$ bits, attained by a projective $N$-qubit strategy with uniform outputs for every $s \in (1, m_N^*]$. |
| `wooltorton_conjecture2_curved` | Wooltorton-Brown-Colbeck Conjecture 2 on $(m_N^*, S]$: unique $\varphi_s \in I_N$ with $s_N(\varphi_s) = s$, universal entropy upper bound $(N - 1) + H_{\mathrm{bin}}((1 - \sin(N \varphi_s))/2)$ for all strategies with $\langle M_N \rangle \ge s$, and exact projective $N$-qubit attainment. |
| `wooltorton_controls_N2_N4_N6` | Exact verified controls for $N = 2$ (CHSH: $m_2^* = 3\sqrt{3}/4$, $F_2(-1) = 1$, $F_2(1) = 5/4$), $N = 4$ ($2.65 < m_4^* < 2.67$), and $N = 6$ ($5.40 < m_6^* < 5.42$). |

The proofs live in [WooltortonMabk](WooltortonMabk.lean): [Trigonometry.lean](WooltortonMabk/Trigonometry.lean) and [Boundary.lean](WooltortonMabk/Boundary.lean) establish the shifted-ratio monotonicity, shifted torus norm duality, strict concavity of $F$, and entropy chain rule; [QuantumBound.lean](WooltortonMabk/QuantumBound.lean) formalizes Halmos POVM dilation, unitary spectral diagonalization, the Werner-Wolf commuting-unitary bound, and explicit $N$-qubit GHZ realizations; and [MainTheorem.lean](WooltortonMabk/MainTheorem.lean) assembles Theorems 1 and 2 and the concrete controls.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-wooltorton-mabk-randomness.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorems open for comparison. [Solution.lean](Solution.lean) imports [WooltortonMabk](WooltortonMabk.lean) and verifies that all five proofs depend strictly on `[propext, Classical.choice, Quot.sound]`.
