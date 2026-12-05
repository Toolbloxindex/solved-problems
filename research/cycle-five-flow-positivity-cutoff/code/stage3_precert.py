"""Discovery: choose stable square minor and approximate strict witness.

The output is not a certificate. stage3_exact.py solves for the remaining
coefficients over Q, and the integer replay checks all boundary states.
"""
import sys
import time

import numpy as np
from scipy.linalg import qr, solve_triangular

from stage3_lp import load

p = sys.argv[1]
t = time.monotonic()
ks, off, idx, v = load(p)
good = np.where(ks == 0)[0]
rows = good[np.load(p+".good-pivots.npy")]
n = 6226
G = np.zeros((len(rows), n), order='F')
for j, i in enumerate(rows):
    l, r = off[i:i+2]
    G[j, idx[l:r]] = v[l:r]
q,r,piv = qr(G, mode='economic', pivoting=True, check_finite=False)
print('square selection', len(rows), np.min(abs(r.diagonal())), time.monotonic()-t, flush=True)
y = np.load(p+'.null.npy') @ np.load(p+'.margin.npz')['x']
x = np.rint(y*2**43).astype(np.int64)
print('rough max', abs(x).max(), 'good residual', np.max(abs(G @ x)), flush=True)
bas, fr = piv[:len(rows)], piv[len(rows):]
M = G[:,bas].astype(np.uint8)
free = x[fr]
assert int(abs(x).max()) * int(np.max(G.sum(axis=1))) < 2**62
rhs = -(G[:,fr].astype(np.int64) @ free)
print('rhs max', abs(rhs).max(), 'check solution approx', np.max(abs(solve_triangular(r[:,:len(rows)], q.T @ rhs)-x[bas])), flush=True)
np.savez(p+'.input.npz', M=M, rhs=rhs, basis=bas, free=fr, free_numer=free)
