#!/usr/bin/env python3
"""Regenerate the split table of the read-once witness (Theorem 6.7 of paper.tex).

Floating-point value iteration for the read-once Bellman recursion (Lemma 6.6)
on the grid of means 2^-11 Z, maximizing H[f^2] - 4.2491 I[f]. The resulting
table only SELECTS the tree; the proof is the exact evaluation performed by
verify_fei_paper.py. Requires NumPy. About 80 s, below 60 MB of memory.
"""
import base64
import hashlib
import resource
import zlib

_limit = 280 * 1024**2
_soft, _hard = resource.getrlimit(resource.RLIMIT_AS)
if _soft == resource.RLIM_INFINITY or _soft > _limit:
    resource.setrlimit(resource.RLIMIT_AS, (_limit, _hard))

import numpy as np

NB, C, EXPECTED = 11, 4.2491, "386e9acf3d2ce1d9309aaec0fdedb5bc9d44220c12f6ba8cde61624fcf09e01b"


def eta(x):
    return np.where(x > 0, -x * np.log2(np.where(x > 0, x, 1)), 0.0)


def solve(c, nb, iters=4000, tol=1e-14):
    n = 1 << nb
    s = np.arange(-n, n + 1) / n
    best = np.full(2 * n + 1, -np.inf)
    best[0] = best[-1] = 0.0
    pol = np.zeros(2 * n + 1, dtype=np.int64)
    for _ in range(iters):
        new, newpol = best.copy(), pol.copy()
        for q in range(1, n + 1):
            p = np.arange(q, 2 * n + 1 - q)
            sa, sb = s[p + q], s[p - q]
            gain = (1 - sa * sa) + (1 - sb * sb) - c * (1 - sa * sb) / 2 + eta(((sa - sb) / 2) ** 2)
            val = (best[p + q] + best[p - q]) / 2 + gain
            upd = val > new[p] + 1e-15
            new[p] = np.where(upd, val, new[p])
            newpol[p] = np.where(upd, q, newpol[p])
        fin = np.isfinite(new)
        done = np.array_equal(fin, np.isfinite(best)) and float(np.max(np.abs(new[fin] - best[fin]))) < tol
        best, pol = new, newpol
        if done:
            break
    return best, pol, s


if __name__ == "__main__":
    best, pol, s = solve(C, NB)
    root = int(np.argmax(best + eta(s * s)))
    raw = np.asarray(pol[1:(2 << NB)], dtype="<u2").tobytes()
    digest = hashlib.sha256(raw).hexdigest()
    print("root index", root, "mean", s[root], "max of H - 4.2491 I (float):", float((best + eta(s * s))[root]))
    print("table sha256", digest, "matches embedded table:", digest == EXPECTED)
    print("encoded table length", len(base64.b64encode(zlib.compress(raw, 9))))
