"""Convert a numerically discovered strict witness to exact integer coefficients."""
import gzip
from math import gcd
import sys
import time
from pathlib import Path

import flint
import numpy as np

p = sys.argv[1]
outfile = sys.argv[2]
t = time.monotonic()
flint.ctx.threads = 4
info = np.load(p+'.input.npz')
M, rhs = info['M'], info['rhs']
k = len(rhs)
a = flint.fmpz_mat(k,k,M.ravel().tolist())
b = flint.fmpz_mat(k,1,rhs.tolist())
print('exact solve start', k, time.monotonic()-t, flush=True)
y = a.solve(b)
print('exact solve complete', time.monotonic()-t, flush=True)
vals = y.entries()
den = flint.fmpz(1)
for z in vals:
    den = den.lcm(z.denominator)
print('common denominator bits', den.bit_length(), flush=True)
coefs = [0] * (k + len(info['free']))
for i,z in zip(info['basis'], vals, strict=True):
    coefs[int(i)] = int(z.numerator * (den // z.denominator))
for i,z in zip(info['free'], info['free_numer'], strict=True):
    coefs[int(i)] = int(den * int(z))
g = gcd(*coefs)
keys = [int(line.split()[0]) for line in Path(p+'.columns').read_text().splitlines()]
with gzip.GzipFile(outfile, 'wb', mtime=0) as out:
    for key, val in zip(keys,coefs,strict=True):
        if val:
            out.write(f'{key:x} {val//g:x}\n'.encode())
print('wrote coefficients', len(coefs), 'max bits', max(abs(z//g).bit_length() for z in coefs), time.monotonic()-t, flush=True)
