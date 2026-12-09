"""Measure dense inverse-image solves and direct phase enumeration."""
import json
from time import perf_counter

import numpy as np

from reproduce import phase_indices

solves = []
for d in (4, 9, 16, 25, 36, 49, 64):
    liouville_dim = d*d
    m = np.eye(liouville_dim, dtype=complex)*0.95
    n = np.arange(liouville_dim)
    reverse = np.arange(d)[::-1]
    k = (d*reverse[:, None]+reverse).ravel()
    m[n, k] += 0.05
    rhs = (np.eye(d, dtype=complex)/d).ravel()
    times = []
    for _ in range(3):
        start = perf_counter()
        x = np.linalg.solve(m, rhs)
        times.append(perf_counter()-start)
    assert np.linalg.norm(m@x-rhs) < 1e-14
    solves.append(dict(d=d, median_seconds=sorted(times)[1], matrix_bytes=m.nbytes))
    del m
phases = []
for r in (2, 3, 4, 5, 6, 7):
    start = perf_counter()
    count, entries = phase_indices(r)
    phases.append(dict(r=r, phase_points=count, entries=entries, seconds=perf_counter()-start))
print(json.dumps(dict(dense_solves=solves, phase_enumeration=phases), indent=2))
