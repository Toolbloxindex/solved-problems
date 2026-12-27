# Exact symmetry groups of the binary and $q$-ary deletion channels

For every deletion probability $d \in (0, 1)$, every blocklength $n \in \mathbb{N}$, and every binary word $x \in \{0, 1\}^n$, the orbit of $x$ under both Pernice's all-length channel group and the independent fixed-blocklength channel group of the binary deletion channel $\mathrm{BDC}_d$ equals its Klein four-group $V_4 = \{\mathrm{id}, \mathrm{flip}, \mathrm{rev}, \mathrm{flip} \circ \mathrm{rev}\}$ orbit and therefore has cardinality at most $4$. This completely resolves Conjecture IV.3 of Francisco Pernice (*58th Annual Allerton Conference*, 2022).

The formalization also determines the exact Burnside orbit count on $\{0, 1\}^n$ and proves the $q$-ary phase transition over any finite alphabet of size $q \ge 2$: the all-length group and every fixed-blocklength group at $n \ge 3$ have order $2 \cdot q!$, whereas at $n = 2$ the fixed-blocklength group enlarges to $q! \cdot 2^{\binom{q}{2}}$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25074934](https://doi.org/10.5281/zenodo.25074934) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/pernice-deletion-channel-symmetry/verify/lean4) · [MIT license](LICENSE)

## Statements

Let `dcProb d x y` denote the Bernoulli($d$) deletion-channel transition probability from `x` to `y`, with symmetry groups `ChannelGroup d`, `UnrestrictedChannelGroup d`, and `FixedLengthChannelGroup d n`, orbits `bdcOrbit`, `bdcFixedOrbit`, `v4OrbitFinset`, and `V_4`-equivalence relation `v4Setoid`, as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `pernice_conjecture_IV_3_resolved` | For every $d \in (0, 1)$, $n \in \mathbb{N}$, and $x \in \{0, 1\}^n$, both `bdcOrbit d n x` and `bdcFixedOrbit d n x` equal `v4OrbitFinset n x`, which has cardinality at most $4$. |
| `pernice_bdc_channelGroup_eq_V4` | For every $d \in (0, 1)$, both `ChannelGroup d` and `UnrestrictedChannelGroup d` on binary words consist precisely of the four canonical maps `bdcCanonical f r`. |
| `pernice_bdc_fixedLengthChannelGroup_eq_V4` | For every $d \in (0, 1)$ and every blocklength $n \in \mathbb{N}$, `FixedLengthChannelGroup d n` consists precisely of the restrictions `bdcCanonicalRestrict n f r`. |
| `pernice_bdc_orbit_count_burnside` | For every $n \ge 1$, $4 \cdot |\{0, 1\}^n / V_4| = 2^n + 2^{\lfloor(n+1)/2\rfloor} + \mathbf{1}_{2 \mid n} 2^{n/2}$. |
| `pernice_qary_phase_transition` | For any finite alphabet $\alpha$ with $|\alpha| = q \ge 2$ and $d \in (0, 1)$, $|\mathrm{ChannelGroup}\,d| = 2 q!$, $|\mathrm{FixedLengthChannelGroup}\,d\,n| = 2 q!$ for all $n \ge 3$, and $|\mathrm{FixedLengthChannelGroup}\,d\,2| = q! \cdot 2^{\binom{q}{2}}$. |

[Basic.lean](PerniceBDC/Basic.lean) defines the Bernoulli deletion-mask channel law and proves normalization and exact `List.Sublist` support characterization. [Reconstruction.lean](PerniceBDC/Reconstruction.lean) proves set-level 1-deletion reconstructibility for all $n \ge 3$. [SubwordPoset.lean](PerniceBDC/SubwordPoset.lean) classifies full and truncated subword-poset automorphisms, and [MainTheorem.lean](PerniceBDC/MainTheorem.lean) and [NonVacuity.lean](PerniceBDC/NonVacuity.lean) complete the symmetry-group classifications and concrete controls.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [PerniceBDC](PerniceBDC.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-pernice-deletion-channel-symmetry.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
