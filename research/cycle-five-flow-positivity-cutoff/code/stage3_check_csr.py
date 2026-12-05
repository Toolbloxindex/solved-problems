"""Exact check of a strict sign witness against the assembled incidence columns."""
from array import array
import gzip
from pathlib import Path
from struct import unpack_from
import sys
import time

p, witness = sys.argv[1:]
t = time.monotonic()
with gzip.open(witness, 'rt') as fp:
    coeff = {int(k, 16): int(w, 16) for k, w in (line.split() for line in fp)}
keys = [int(line.split()[0]) for line in Path(p + '.columns').read_text().splitlines()]
assert not (coeff.keys() - set(keys))
w = [coeff.get(k, 0) for k in keys]
# Use lower bounds for positive rows. The good rows use arbitrary integers.
shift = max(abs(x).bit_length() for x in w) - 42
lower = [x >> shift for x in w]
raw = Path(p+'.csr').read_bytes()
counts = [0,0,0]
floor = None
pos = 0
for line in Path(p+'.states').read_text().splitlines():
    s, typ = line.split()
    typ = int(typ)
    (k,) = unpack_from('<H', raw, pos)
    lo = pos + 2
    ids = array('H')
    ids.frombytes(raw[lo:lo + 2*k])
    if sys.byteorder != 'little':
        ids.byteswap()
    vals = raw[lo + 2*k:lo + 3*k]
    vec = lower if typ else w
    value = sum(vec[j]*v for j,v in zip(ids,vals,strict=True))
    if typ:
        assert value > 0, (s,value,typ)
        floor = value if floor is None else min(floor, value)
    else:
        assert value == 0, (s,value)
    counts[typ] += 1
    pos = lo + 3*k
assert pos == len(raw) and counts == [5697,7455,22370]
print('Exact assembled-matrix replay: counts', counts, 'minimum scaled lower bound', floor, 'shift', shift, 'seconds', time.monotonic() - t)
