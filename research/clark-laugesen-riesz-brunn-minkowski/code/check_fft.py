#!/usr/bin/env python3
"""Compare dense and zero-padded FFT products and time both QP backends."""
import json

import numpy as np

from probe import cells, dense_matvec, evaluate, fft_matvec, kernel_table, minkowski, motifs

differences = []
for d in (1, 2, 3):
    shapes = [{(0,), (2,)}] if d == 1 else [minkowski(k, l) for _, k, l in motifs(d)]
    for base in shapes:
        points = cells(base, 2)
        p = max(d - 2, 0) + 0.5
        a, t = kernel_table(points, p, 5, "average")
        v = np.cos(np.arange(len(a)))
        old, new = dense_matvec(a, t)(v), fft_matvec(a, t)(v)
        assert np.allclose(old, new, rtol=2e-12, atol=2e-12)
        differences.append(float(np.max(np.abs(old - new))))

points = cells({(0, 0)}, 32)
dense, _ = evaluate(points, 32, 0.5, 10, "average")
fft, _ = evaluate(points, 32, 0.5, 10, "average", "fft")
fft_fine, _ = evaluate(cells({(0, 0)}, 64), 64, 0.5, 10, "average", "fft")
assert abs(dense["capacity"] - fft["capacity"]) < 1e-10
print(json.dumps(dict(matvec_checks=len(differences), max_matvec_disagreement=max(differences),
                      dense_1024=dense, fft_1024=fft, fft_4096=fft_fine), indent=2))
