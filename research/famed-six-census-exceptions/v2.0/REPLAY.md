# Reproduce the fourteen-crossing census verification

Unpack the v2.0 certificate archive. Use CPython 3.13.18 in SageMath 10.10, SnapPy 3.3.2, snappy-manifolds 1.4 and Regina 7.4.1. Set `SPY` to that Sage Python and put its bin directory on `PATH` for GAP. Run from the extracted archive root.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p .work/stage-2 .work/dot-sage
export DOT_SAGE="$PWD/.work/dot-sage" TMPDIR="$PWD/.work"
sha256sum -c SHA256SUMS
nice -n 10 "$SPY" -B stage-2/six-counts.py
nice -n 10 "$SPY" -B stage-2/marking.py stage-2/labels.json
for N in 0 1 2 3; do
  nice -n 10 "$SPY" -B stage-2/audit.py stage-2/witnesses.jsonl.gz --all --shards 4 --shard "$N"
done
```

The marking replay yields 17,796 trivial-group presentations and five positive Regina sphere recognitions. Compare the four audit shards with `verification/upper-audit-*.jsonl`, and the six original counts with `stage-2/six-counts.jsonl`. The replays share SnapPy’s certified interval kernel. The witnesses store local vertex permutations, exact rational meridian data and strict positive lower bounds. The verifier derives the matrices from the original census gluing. The eight controls recheck the conventions and the six exceptional witnesses. The independent affine-space test checks 129 cases against both pivot orders and rejects deliberately incorrect peripheral choices.

```sh
nice -n 10 "$SPY" -B stage-2/audit.py stage-2/witnesses.jsonl.gz --boundaries
nice -n 10 "$SPY" -B code/replay.py
nice -n 10 "$SPY" -B code/recheck.py
nice -n 10 "$SPY" -B redteam-1/check.py
nice -n 10 "$SPY" -B verification/check_angles.py data/witnesses.json
```

Download `Organized_at_most_23_tets.rga` to `.work/authors.rga` from [Guilloux’s archive for Theorem 3.1](https://perso.imj-prg.fr/antonin-guilloux/famed-exploration-of-andersen-kashaev-volume-conjecture/). The boundary checker accounts for 59,937 input labels, 13 nonhyperbolic labels and 59,924 hyperbolic labels. The exhaustive archive replay checks the 42,117 earlier witnesses, including 15 certified canonical-retriangulation fallbacks. Each affine offset in those witnesses is zero.

```sh
printf '%s\n' '38367ea711d1ecaaf6701127d39b1ef044ebfb3d9583ce000d71a24f35682cf6  .work/authors.rga' | sha256sum -c
nice -n 10 "$SPY" -B stage-2/domain.py
nice -n 10 "$SPY" -B redteam-1/archive_check.py --per-group 0
```

The [v1.0 paper and archive](https://doi.org/10.5281/zenodo.24900319) preserve the earlier two numbered results. The v1.0 certificate archive SHA-256 is `8b1f9a1c2f89af0733c3c0ec7e72f1196e85eedb9c66ce90537c13c51cc4f910`.

OpenAI Codex (GPT-6 family) produced the programs, replay checks and exposition. The mathematics is computer-verified with independent machine review. Human expert and Lean verification remain pending. Text and PDF are CC BY 4.0. Project code is Apache-2.0.
