# Replay

OpenAI Codex (GPT-6 family) produced the campaign implementation and documentation. Run from the campaign root using CPython 3.13.18 in SageMath 10.10, with SnapPy 3.3.2, snappy-manifolds 1.4 and Regina 7.4.1. The original run read an existing conda-forge Sage environment and put Sage's writable cache in this campaign. Set `SPY` to an equivalent Sage Python and put its bin directory on `PATH` for GAP.

```sh
mkdir -p .work/dot-sage
export DOT_SAGE="$PWD/.work/dot-sage" TMPDIR="$PWD/.work"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
sha256sum -c data/SHA256SUMS
nice -n 10 "$SPY" -B code/replay.py
nice -n 10 "$SPY" -B code/recheck.py
```

The positive certificate replay regenerates the marked exterior identifications, all check results and both precisions from the saved labels. In the pinned environment the 80-bit endpoints are compared as exact dyadic rationals. A fresh numerical seed or other interval backend may yield different boxes. Positive lower bounds and validated gluing equations are the relevant conditions.

To reproduce the published Table 2 and the archived nine-tetrahedron K7a1 witness, download Guilloux's original archive via the link below to `.work/authors.rga` and check its SHA-256 before running the table command. The packet label is `K7a1 (9 tetrahedra after retriangulation)`. The original software is FAMEDExploration, Antonin Guilloux, [GitLab, AFL-3.0](https://plmlab.math.cnrs.fr/guilloux/FAMEDexploration) (consulted at `4f12dce22733028e07e965ab2563bec298061346`). This implementation builds the matrices directly from the definitions, with the SnapPy shape-column convention checked against Guilloux's `NZ_data.py`. [Archive download](https://perso.imj-prg.fr/antonin-guilloux/wp-content/uploads/guilloux-pub/Organized_at_most_23_tets.rga)

```sh
printf '%s\n' '38367ea711d1ecaaf6701127d39b1ef044ebfb3d9583ce000d71a24f35682cf6  .work/authors.rga' | sha256sum -c
nice -n 10 "$SPY" -B code/probe.py table
nice -n 10 "$SPY" -B code/probe.py K7a1 --beam 0 --radius 3 --visits 500
nice -n 10 "$SPY" -B code/probe.py K13a1017 --diagrams 12 --radius 3 --visits 500
nice -n 10 "$SPY" -B code/probe.py K14a3125 --radius 3 --visits 500
nice -n 10 "$SPY" -B code/generalized.py K13a1017
```

Use the other named knots as the argument to `generalized.py` for their direct search. The bounded classical logs include requested parameters in the commands above, visited and duplicate signatures, explicit Pachner moves and outcome counts. Search CPU times vary with machine load and alternate-diagram simplification can change the order of the hits. The durable classical proof objects are the saved labelled triangulations and marked verification. In the alternate-diagram case the PD and the exact Pachner starting signature are both recorded because SnapPy can simplify the same PD to different starting triangulations.
