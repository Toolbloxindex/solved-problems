"""Numerical discovery of the C12 nullspace; not part of exact replay."""
import sys
import time

import numpy as np
from scipy.linalg import qr

from stage3_lp import load

p = sys.argv[1]
t = time.monotonic()
ks, off, idx, v = load(p)
g, b = np.where(ks == 0)[0], np.where(ks != 0)[0]
n = 6226
A = np.zeros((n, len(g)), order='F')
for j, i in enumerate(g):
    l, r = off[i:i+2]
    A[idx[l:r], j] = v[l:r]
q, r, piv = qr(A, mode='full', pivoting=True, check_finite=False)
diag = abs(r.diagonal())
d = int(sum(diag > 1e-7))
print('QR pivot count', d, 'nonzero/zero boundary', min(diag[:d]),
      max(diag[d:], default=0), 'seconds', time.monotonic()-t, flush=True)
z = np.ascontiguousarray(q[:, d:])
np.save(p + '.null.npy', z)
np.save(p + '.good-pivots.npy', piv[:d])
B = np.empty((len(b), z.shape[1]))
for j in range(0, len(b), 400):
    dense = np.zeros((min(400, len(b) - j), n))
    for a, i in enumerate(b[j:j+400]):
        l, r = off[i:i+2]
        dense[a, idx[l:r]] = v[l:r]
    B[j:j+400] = dense @ z
print('projection ready', B.shape, 'row norm range',
      np.percentile(np.linalg.norm(B, axis=1), [0, 100]), time.monotonic()-t, flush=True)
np.save(p + '.quot.npy', B)
