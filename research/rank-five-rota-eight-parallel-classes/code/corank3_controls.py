#!/usr/bin/env python3
"""Falsification tests for the binary witness codec, including the Hall test."""
import itertools as it
from pathlib import Path
import subprocess
import sys
import tempfile


def main(check, hosts, path):
    data = Path(path).read_bytes()
    prefix = b'ROTA-CORANK3-v1\n'
    assert data.startswith(prefix)
    hdr = len(prefix)
    # Count earlier U(5,7) row orbits independently by explicit S_7 expansion.
    b = [x for x in range(128) if x.bit_count() == 5]
    act = [[sum(1 << p[i] for i in range(7) if x >> i & 1) for x in b]
           for p in it.permutations(range(7))]
    covered = set()
    count = 0
    target = (61,62,91,103)
    for q in sorted(it.combinations_with_replacement(b, 4), key=lambda t: t[::-1]):
        if q in covered:
            continue
        if q == target:
            break
        ids = tuple(b.index(x) for x in q)
        covered.update(tuple(sorted(a[i] for i in ids)) for a in act)
        count += 1
    else:
        raise ValueError('target not an orbit representative')
    # First five hosts contribute 1+5+5+5+4 records.
    off = hdr + 3*(20+count)
    bad = [
        ('wrong-magic', b'x'+data[1:], 'magic'),
        ('too-short', data[:-1], 'permutation byte'),
        ('trailing-byte', data+b'\0', 'extra certificate payload'),
        ('invalid-permutation', data[:hdr]+bytes([120])+data[hdr+1:], 'permutation byte'),
        ('repeated-point', data[:hdr]+bytes([0])+data[hdr+1:], 'bad grid in host 0'),
        # Each column has four distinct points, but two hyperplanes coincide.
        ('independent-columns-but-hall-fails', data[:off]+bytes([7,50,57])+data[off+3:],
         f'bad grid in host 5 at record {count}'),
    ]
    with tempfile.TemporaryDirectory(dir=Path(path).parent) as tmp:
        p = Path(tmp)/'bad.bin'
        for test, changed, error in bad:
            p.write_bytes(changed)
            r = subprocess.run([check,hosts,str(p)],stdout=subprocess.DEVNULL,
                               stderr=subprocess.PIPE,text=True,check=False)
            assert r.returncode == 1 and error in r.stderr, (test,r.returncode,r.stderr)
            print(test, r.stderr.strip(), sep='\t', flush=True)


if __name__ == '__main__':
    main(*sys.argv[1:])
