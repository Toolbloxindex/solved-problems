# Reflection-odd spectra lie in reflection-even spectra at zero momentum in odd periodic XYZ chains

For every odd chain length $N \ge 1$ and both spin-parity sectors $s = \pm 1$, the characteristic polynomial of the periodic spin-1/2 XYZ Hamiltonian $H_N(J_x, J_y, J_z; E_0)$ restricted to the zero-momentum, spin-parity-$s$, reflection-odd subspace $V_{N,s}^-$ divides the characteristic polynomial restricted to the reflection-even subspace $V_{N,s}^+$ universally in $\mathbb{Q}[J_x, J_y, J_z, E_0][\lambda]$, with monic quotient of exact degree $2^{(N-1)/2} = \dim V_{N,s}^+ - \dim V_{N,s}^-$. Specializing to $\mathbb{C}^4$ gives algebraic eigenvalue multiplicity inclusion for all complex couplings and settles Conjecture 2 of Hagendorf and Fendley (*J. Stat. Phys.* **146**, 2012, 1122-1155) on the supersymmetric locus $J_x J_y + J_x J_z + J_y J_z = 0$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24991490](https://doi.org/10.5281/zenodo.24991490) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/hagendorf-fendley-eight-vertex-susy/verify/lean4) · [MIT license](LICENSE)

## Statements

Over any commutative $\mathbb{Q}$-algebra $R$, [Challenge.lean](Challenge.lean) defines the $2^N$-dimensional spin space `SpinSpace R N := (Fin N → Bool) → R`, the periodic XYZ Hamiltonian `xyzHamiltonian`, the discrete symmetry operators `translationMatrix`, `reflectionMatrix`, and `spinParityMatrix`, and the joint eigenspaces `VPlus R N s` and `VMinus R N s`, and states the spectral theorems directly for the restricted endomorphisms `H.mulVecLin.restrict hPlus` and `H.mulVecLin.restrict hMinus`.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `hagendorf_fendley_theorem_1_charpoly_dvd` | Over $R_3 = \mathbb{Q}[J_x, J_y, J_z]$ for odd $N \ge 1$ and $s \in \{\pm 1\}$, $\dim V_{N,s}^+ = \dim V_{N,s}^- + 2^{(N-1)/2}$, $\chi^- \mid \chi^+$, and $\chi^+ = \chi^- Q$ for a monic $Q$ of degree $2^{(N-1)/2}$. |
| `hagendorf_fendley_theorem_1_universal_E0` | Universal characteristic polynomial divisibility $\chi^- \mid \chi^+$ over $\mathbb{Q}[J_x, J_y, J_z, E_0]$. |
| `hagendorf_fendley_corollary_complex_all_couplings` | For all $(J_x, J_y, J_z, E_0) \in \mathbb{C}^4$, exact dimension gap, $\chi^- \mid \chi^+$, and $\operatorname{rootMultiplicity}_E(\chi^-) \le \operatorname{rootMultiplicity}_E(\chi^+)$ for every $E \in \mathbb{C}$. |
| `hagendorf_fendley_corollary_supersymmetric_locus` | Along $J_x = 1 + \zeta$, $J_y = 1 - \zeta$, $J_z = (\zeta^2 - 1)/2$, $E_0 = N(3 + \zeta^2)/4$, we have $J_x J_y + J_x J_z + J_y J_z = 0$ and full spectral multiplicity inclusion. |
| `hagendorf_fendley_control_N7` | At $N = 7$, $\dim V_{7,s}^+ = 9$, $\dim V_{7,s}^- = 1$, and $\chi^- \mid \chi^+$ over $\mathbb{Q}[J_x, J_y, J_z][\lambda]$. |

[SpinChain.lean](HagendorfFendley/SpinChain.lean) proves the Pauli algebra, symmetry commutations, orbit bases, and the dimension gap. [TransferMatrix.lean](HagendorfFendley/TransferMatrix.lean) constructs the eight-vertex transfer matrix, proves $[H_N, \tau_N] = 0$ via the local divergence identity, and establishes the parity-odd intertwiner. [FreeFermion.lean](HagendorfFendley/FreeFermion.lean) constructs Jordan-Wigner Slater states and proves generic injectivity at a real free-fermion point. [MainTheorem.lean](HagendorfFendley/MainTheorem.lean) executes the polynomial descent to universal characteristic polynomial divisibility and verifies $N = 3, 5, 7$ controls.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-hagendorf-fendley-eight-vertex-susy.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [HagendorfFendley](HagendorfFendley.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-hagendorf-fendley-eight-vertex-susy.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
