# Verification notes

**LEAN4_FULL_FORMALIZATION_COMPLETE**

Use the pinned Lean 4.33.1 toolchain and the existing shared dependency cache.
Run each build to completion before starting another one.

```sh
LEAN_NUM_THREADS=2 nice -n 10 lake build
```

The integer proof can be checked separately with

```sh
LEAN_NUM_THREADS=2 nice -n 10 lake build UnionClosed040111.Cert.Band22
```

## Input representation

The input tables and witness proposals come from the supplied Python verifier
for the exact threshold 40111/100000. All certificate inputs are self-contained inside the Lean source tree.

* Node fields occupy 72 bits each. The six fields are the coordinate, three
  multipliers, a lower entropy bound and an upper entropy bound.
* A reference occupies five 40-bit fields. Both signed entries have an offset
  of 100000000000. The comparison moves the negative terms across the
  inequality before doing natural number arithmetic.
* Each grid witness uses 8 bits for the reference index and 64 bits for the
  proposed label split. The checker verifies feasibility and positive support.
* The 544-bit dual witnesses store four 80-bit weights and a 224-bit odds
  numerator. For the scalar branch the whole field is available as an upper
  bound on the square root. Lean checks the square inequality directly.
* Each band is checked separately, including repetitions of a reference pair
  across bands. This covers all 96596 obligations, representing 85155 distinct
  pairs. No argument about the success or convergence of the witness search
  is required.

## Arithmetic and coverage

All row proofs use kernel reduction. The local arithmetic notation expands
directly to the corresponding natural number operations. The logarithm uses a
packed 257-entry mantissa table, a 24-term series for the table and a four-term
series for the residual. The carry calculation in `guess` only proposes a
binary exponent. The function `exponent` checks both bounding powers of two
and falls back to the mathematical binary logarithm.

`checkGrid` expands each weighted binary divergence into mass times log mass.
It bounds the resulting positive and negative terms separately. This changes
the placement of integer rounding relative to Python. It retains the same
scale, threshold, band endpoints, nodes and reference rows. The endpoint
bounds have two extra units of slack at scale 10^21. The upper endpoint
bounds also account for the cross-entropy against each incident midpoint.

`batch_spec` extracts individual Boolean checks. `covers_step` adds one
complete row to an initial segment, including the diagonal.
`Verified` records the table checks and coverage of both triangular domains.
Each step of `Chain` identifies adjacent endpoints by equality in the type.
The certificates are ordered from highest entropy to lowest. Band numbering
in filenames starts at zero.

The separate Python round-trip audit decoded the generated integers and
recomputed all 114448 grid comparisons and all 96596 dual comparisons.
The smallest surplus rounded down to trillionths was 388231. Regeneration in
a temporary directory reproduced every band and grid file byte for byte.
These are reproducibility checks. The Lean proof terms do not import the
output of the audit.

## Certificate build record

The first band compiled in 28 seconds in the recorded run. Checking the
remaining certificates was split into two sessions, with a checkpoint after
the grid of band 4. The last session completed through band 22. The largest
certificate source is band 17 at 1240258 bytes. The two certificate build
sessions reported 852976 KiB and 845768 KiB maximum resident memory.
The sessions took about 31 minutes of combined wall time on a shared machine.
CPU time for the first session was not recorded separately.

The analytical files import Mathlib and require more resident memory than the
integer certificates. All builds used two Lean threads and nice level 10.
A memory monitor stopped several development attempts before the 3 GiB cap.

## Whole-library verification

The root imports `UnionClosed040111.AxiomsCheck`, which imports
`UnionClosed040111.Main`. All 86 project Lean files are reachable from this
root. The build in the configured workspace completed successfully with
2302 jobs, zero errors and zero warnings. The last build that elaborated
the main theorem and the audit module took 78.83 seconds and reported
2804316 KiB peak resident memory per process, about 2.67 GiB. This was an
incremental build using the already compiled certificates and the shared
Mathlib cache. The time excludes earlier certificate and analytic builds.

The 134 dependency reports from `AxiomsCheck.lean` were checked against
the allowed set. The main family theorem and the entropy theorem both
reported exactly `[propext, Classical.choice, Quot.sound]`.

| Reported dependencies | Count |
| --- | --- |
| `[propext, Classical.choice, Quot.sound]` | 108 |
| `[propext, Quot.sound]` | 25 |
| `[propext]` | 1 |

A source scan found no proof placeholders, extra axioms, native decision
procedure or implementation overrides. All generated
row proofs use `decide +kernel`. The external inputs serve only to produce
numerals for the checker. The library builds without Python or the paper.

## Proof map

Names below are relative to the `UnionClosed040111` namespace. The
arithmetic and certificate results are in its `Cert` namespace.

| Part of the argument | Main declarations |
| --- | --- |
| Finite distributions and Shannon entropy | `Dist`, `H_chain_rule`, `H_pi`, `H_condIndepCopy`, `H_cond_le_of_factor_on_supp` |
| Family reduction | `code_inj`, `uniform_bit`, `gain_impossible`, `frequency_of_labelled` |
| Forecasts, private rounding and labels | `round_forecast`, `grid_split`, `one_copy`, `link_law`, `Choice.root_law`, `Choice.input_marginal` |
| Shared information and conditioning costs | `shared_information`, `augmented_change`, `Matched.accounting`, `Matched.site_cost`, `channel_cost` |
| Four indicators and the scalar and cubic estimates | `shearer_four`, `four_indicators`, `B₀_quadratic`, `scalar_posterior`, `cubic_posterior` |
| Projection and decoupling | `kl_project`, `local_posterior`, `square_decoupling`, `decouple`, `high_average` |
| Enclosures and checked inputs | `atanh_lo`, `table_enclosure`, `log_enclosure`, `h_enclosure`, `exp_hi`, `grid_bound`, `dual_sound`, `exact_certificate` |
| Ordering and permutations | `oriented_policy`, `reference_post`, `high_strategy` |
| Low entropy | `low_intervals`, `diag_estimate`, `size_bias`, `loss_bound`, `bonus_lower`, `low_finish`, `low_strategy` |
| Conditional sampling and entropy sums | `choose_site`, `Choice.local_gain`, `Choice.double_entropy`, `Choice.return_entropy`, `gain_from_sites` |
| Arbitrary finite coordinates and conclusion | `labelled_fin`, `reindex_labelled`, `labelled_inequality`, `union_closed_frequency` |

The finite distribution library in `Entropy.lean` adapts the supplied
`PFRLogM/Entropy.lean` helper to this namespace. Each theorem is checked
in this project. The analytic low-entropy proof includes 180 rational
subinterval checks and handles the zero-entropy case. At the common endpoint
3/10000 both strategies are available.

## Certificate inventory

Endpoints in the table are integer numerators with denominator 1000000000.
`chain22` covers the closed interval from 300000 to 700000000 in these
units. The theorem `log_two_top` gives the required upper endpoint.
Both counts on each row include the diagonal.

| Band | Lower | Upper | Nodes | References | Grid checks | Dual checks |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 611446290 | 700000000 | 70 | 55 | 2485 | 1540 |
| 1 | 581681420 | 611446290 | 82 | 71 | 3403 | 2556 |
| 2 | 563913050 | 581681420 | 96 | 75 | 4656 | 2850 |
| 3 | 547670810 | 563913050 | 160 | 102 | 12880 | 5253 |
| 4 | 531461110 | 547670810 | 239 | 125 | 28680 | 7875 |
| 5 | 515273150 | 531461110 | 163 | 103 | 13366 | 5356 |
| 6 | 493213630 | 515273150 | 98 | 78 | 4851 | 3081 |
| 7 | 457886280 | 493213630 | 87 | 72 | 3828 | 2628 |
| 8 | 403073200 | 457886280 | 66 | 64 | 2211 | 2080 |
| 9 | 315023560 | 403073200 | 53 | 64 | 1431 | 2080 |
| 10 | 262747210 | 315023560 | 55 | 61 | 1540 | 1891 |
| 11 | 170000000 | 262747210 | 53 | 62 | 1431 | 1953 |
| 12 | 97000000 | 170000000 | 54 | 68 | 1485 | 2346 |
| 13 | 55000000 | 97000000 | 59 | 86 | 1770 | 3741 |
| 14 | 31000000 | 55000000 | 63 | 97 | 2016 | 4753 |
| 15 | 18000000 | 31000000 | 68 | 102 | 2346 | 5253 |
| 16 | 10000000 | 18000000 | 77 | 104 | 3003 | 5460 |
| 17 | 5600000 | 10000000 | 78 | 134 | 3081 | 9045 |
| 18 | 3100000 | 5600000 | 82 | 87 | 3403 | 3828 |
| 19 | 1700000 | 3100000 | 87 | 101 | 3828 | 5151 |
| 20 | 930000 | 1700000 | 88 | 89 | 3916 | 4005 |
| 21 | 500000 | 930000 | 92 | 130 | 4278 | 8515 |
| 22 | 300000 | 500000 | 95 | 103 | 4560 | 5356 |
