#!/usr/bin/env python3
"""Audit clauses actually replayed, not Song's SB generator. CPython, campaign cwd.

Usage: python3 -B code/redteam2-encoding.py CTC_DIR LEAN_CNF BRANCH_DIRECTORY
CTC_DIR is Filkovic's pinned ctc, needed to recover the base DIMACS variable names.
LEAN_CNF is the matching formulaOf DIMACS independently printed by Lean.
"""
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

ctc, lean_file, branches = map(Path, sys.argv[1:])
sys.path.insert(0, str(ctc.resolve()))
from thrackle import boolexpr as B
from thrackle.formula import dimacs, formula

# Build directly from the three vertex paths (Song §6.2 labels).
paths = ((0, 2, 1), (0, *range(3, 10), 1), (0, *range(10, 17), 1))
edges = [p for row in paths for p in zip(row, row[1:])]
rot = {0: [0, 2, 10], 1: [1, 17, 9]}
base, S, O = formula(17, edges, rot)
base_bytes = dimacs(base).encode()
assert base.nv == 554857 and len(base.clauses) == 1848664
assert base_bytes == lean_file.read_bytes()
assert sha256(base_bytes).hexdigest() == '04261b5c82372076e5021c633af04f6b4de534b1023e43dabddc39f9d5f96df2'
print('Independent Lean base = compared Python base = Song Appendix A, 1848664 clauses')

# Verify the seven files are precisely that base, a common extension, then
# the indicated units. Hash and compare exact bytes, not just clause counts.
units = {}
sb_bytes = None
for part in ('0', '1a', '1b', '2a', '2b', '3a', '3b'):
    data = (branches / f'theta_2_8_8_rot1_sb_b{part}.cnf').read_bytes()
    head, body = data.split(b'\n', 1)
    clauses = 1867610 + (2 if part == '0' else 3)
    assert head == f'p cnf 560119 {clauses}'.encode()
    assert body.startswith(base_bytes.split(b'\n', 1)[1])
    lines = body[len(base_bytes.split(b'\n', 1)[1]):].splitlines(keepends=True)
    sb = b''.join(lines[:18946])
    assert len(lines) == clauses - 1848664
    if sb_bytes is not None:
        assert sb == sb_bytes
    sb_bytes = sb
    unit_lines = [tuple(map(int, row.split())) for row in lines[18946:]]
    assert all(len(row) == 2 and row[1] == 0 for row in unit_lines)
    units[part] = tuple(row[0] for row in unit_lines)
assert sha256(b'p cnf 560119 1867610\n' + base_bytes.split(b'\n', 1)[1] + sb_bytes).hexdigest() == '149bbdf740a109ec8c0c9460529d0de0bc3a265963bb212740a8ff861d55b572'
split = tuple(base.var[S[k].id] for k in ((0, 3), (0, 11), (1, 12)))
assert split == (1826, 2366, 2478)
for bits in product((False, True), repeat=3):
    setting = {v if bit else -v for v, bit in zip(split, bits)}
    assert sum(set(row) <= setting for row in units.values()) == 1
print('7 distinct cubes partition all 8 bit settings; common SB hash agrees')

# Small symbolic DAG independent of the generator. IDs represent truth
# functions, negative IDs are complements, 1 is true. Never expands prefixes.
@cache
def symbol(*key):
    symbol.count += 1
    return symbol.count
symbol.count = 1

def conj(args):
    args = set(args) - {1}
    if -1 in args or any(-a in args for a in args):
        return -1
    if not args:
        return 1
    if len(args) == 1:
        return args.pop()
    return symbol('and', *sorted(args))

def xor(a, b):
    if a in (1, -1):
        return -a*b
    if b in (1, -1):
        return -b*a
    if abs(a) == abs(b):
        return -1 if a == b else 1
    return (1 if a*b > 0 else -1) * symbol('xor', *sorted((abs(a), abs(b))))

inputs = {base.var[n.id]: n.args[0] for n in (*S.values(), *O.values())}
assert (len(S), len(O), len(inputs)) == (132, 1806, 1938)
assignment = {v: symbol('atom', name) for v, name in inputs.items()}
# A suffix may reuse a base gate defined by the upstream Tseitin clauses.
by_base_id = {base.var[b.id]: b for b in B._TABLE.values() if b.id in base.var}
reused = set()

@cache
def from_base(b):
    op = b.op
    if op == 'var':
        return symbol('atom', b.args[0])
    if op == 'const':
        return 1 if b.args[0] else -1
    vals = [from_base(a) for a in b.args]
    if op == 'not':
        return -vals[0]
    if op == 'and':
        return conj(vals)
    assert op == 'xor'
    return xor(*vals)

def evaluate(lit):
    v = abs(lit)
    if v not in assignment:
        assert v in by_base_id, f'unbound variable {v}'
        reused.add(v)
        assignment[v] = from_base(by_base_id[v])
    return assignment[v] if lit > 0 else -assignment[v]

# Parse finalized definitions as stored in the actual CNF, checking each
# defining clause including its converse; then interpret asserted clauses.
records = [tuple(map(int, row.split())) for row in sb_bytes.splitlines()]
assert all(row[-1] == 0 and all(0 < abs(v) <= 560119 for v in row[:-1]) for row in records)
rows = [row[:-1] for row in records]
i, actual, defined = 0, [], set()
while i < len(rows):
    cur = rows[i]
    v = -cur[0]
    if len(cur) == 2 and v > base.nv:
        args = []
        while len(rows[i]) == 2 and rows[i][0] == -v:
            args.append(rows[i][1])
            i += 1
        assert len(args) >= 2 and rows[i] == (v, *(-a for a in args))
        value = conj(evaluate(a) for a in args)
        i += 1
    elif len(cur) == 3 and v > base.nv:
        _, a, b = cur
        assert rows[i:i+4] == [(-v, a, b), (-v, -a, -b), (v, -a, b), (v, a, -b)]
        value = xor(evaluate(a), evaluate(b))
        i += 4
    else:
        actual.append(-conj(-evaluate(a) for a in cur))
        i += 1
        continue
    assert v not in assignment and v not in defined
    assignment[v] = value
    defined.add(v)
assert defined == set(range(554858, 560120))

# Build the group at the vertex level. Edge images also yield reversal flags.
identity = tuple(range(17))
rev = list(identity)
swap = list(identity)
for p in paths:
    for u, v in zip(p, p[::-1]):
        rev[u] = v
for u, v in zip(paths[1], paths[2]):
    swap[u], swap[v] = v, u
ops = [(identity, False), (tuple(swap), True), (tuple(rev), True),
       (tuple(swap[rev[u]] for u in identity), False)]
for (u, r), (v, s) in product(ops, repeat=2):
    assert (tuple(u[v[w]] for w in identity), r ^ s) in ops
index = {frozenset(e): i for i, e in enumerate(edges)}
K = [('s', *k) for k in sorted(S)] + [('o', *k) for k in sorted(O)]
natural = {k: symbol('atom', '_'.join(map(str, k))) for k in K}
expected = []
for p, mirror in ops[1:]:
    image = [index[frozenset((p[u], p[v]))] for (u, v) in edges]
    back = {e: f for f, e in enumerate(image)}
    flip = [(p[u], p[v]) != edges[image[e]] for e, (u, v) in enumerate(edges)]
    for v in rot:
        z = [image[e] for e in rot[v]]
        if mirror:
            z.reverse()
        w = rot[p[v]]
        assert any(z[i:] + z[:i] == w for i in range(3))
    transformed = []
    for kind, *key in K:
        x = [back[e] for e in key]
        if kind == 's':
            a, b = x
            k = ('s', *sorted(x))
            neg = (a > b) ^ mirror ^ flip[a] ^ flip[b]
        else:
            a, b, c = x
            k = ('o', a, *sorted((b, c)))
            neg = (b > c) ^ flip[a]
        transformed.append(-natural[k] if neg else natural[k])
    assert {abs(v) for v in transformed} == set(natural.values())
    prefix = 1
    winners = []
    for a, b in zip(natural.values(), transformed, strict=True):
        winners.append(conj((prefix, -a, b)))
        prefix = conj((prefix, -xor(a, b)))
    expected.append(-conj(-x for x in (*winners, prefix)))
assert sorted(actual) == sorted(expected)
print(f'Exact DAG agreement for the three lex tests; {len(defined)} defined auxiliary variables, {len(reused)} reused base gates')
