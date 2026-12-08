#!/usr/bin/env python3
"""Check source controls, the two-copy witness and the proof's identities."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import isclose, log, log2, sqrt
from pathlib import Path
import random


def marginal(table, keys):
    out = defaultdict(int)
    for atom, p in table.items():
        out[tuple(atom[k] for k in keys)] += p
    return dict(out)


def entropy(table, keys):
    return -sum(float(p) * log2(p) for p in marginal(table, keys).values() if p)


def conditional(table, a, b):
    return entropy(table, a+b) - entropy(table, b)


def mi(table, a, b, given=()):
    return conditional(table, a, given) + conditional(table, b, given) - conditional(table, a+b, given)


def independent(table, a, b):
    joint = marginal(table, a+b)
    left, right = marginal(table, a), marginal(table, b)
    return all(joint.get(u+v, 0) == pu*pv for u, pu in left.items() for v, pv in right.items())


def given(table, a, bit):
    restricted = {atom: p for atom, p in table.items() if atom[a] == bit}
    total = sum(restricted.values())
    return {atom: p/total for atom, p in restricted.items()}


def close(a, b):
    assert isclose(a, b, abs_tol=2e-12, rel_tol=0), (a, b)


def h(p):
    return -sum(float(t)*log2(t) for t in (p, 1-p) if t)


def four(alpha, beta):
    return {(0, 0, 0): 1.5-alpha-beta, (0, 0, 1): alpha-0.5,
            (0, 1, 0): beta-0.5, (1, 1, 1): 0.5}


def source_controls():
    a, b, c, d = (0,), (1,), (2,), (3,)
    p = F(1, 5)
    claim6 = {(1,0,0,0): p, (0,1,1,1): p, (1,1,0,0): F(1,4)-p,
              (1,1,1,1): F(1,4)-p, (1,1,0,1): F(1,4), (1,1,1,0): F(1,4)}
    p = F(7, 20)
    claim7 = {(1,0,0,0): p, (0,1,1,1): p, (1,1,0,1): F(1,2)-p, (1,1,1,0): F(1,2)-p}
    out = {}
    for name, table in [('claim6_p_0.2', claim6), ('claim7_p_0.35', claim7)]:
        assert sum(table.values()) == 1
        for k in (2, 3):
            for i in (0, 1):
                assert independent(given(table, k, i), a, b)
        out[name] = dict(x=mi(table, a, b, c), y=mi(table, a, b, d), z=mi(table, c, d), r=mi(table, a, b))
        close(out[name]['x'], 0)
        close(out[name]['y'], 0)
    assert independent(claim6, c, d)
    close(out['claim7_p_0.35']['r'], 2*h(p)-h(2*p)-2*p)
    close(out['claim7_p_0.35']['z'], 1-h(2*p))

    for name, alpha, beta in [('four_atom_seam', 1/sqrt(2), 1/sqrt(2)), ('four_atom_asymmetric', 0.6, 0.7)]:
        table = four(alpha, beta)
        x = conditional(table, a, b)
        y = conditional(table, a, c)
        z = mi(table, b, c)
        close(x, beta*h(0.5/beta))
        close(y, alpha*h(0.5/alpha))
        close(z, h(alpha)+h(beta)-entropy(table, b+c))
        out[name] = dict(alpha=alpha, beta=beta, x=x, y=y, z=z, sum=x+y+z)
    close(out['four_atom_seam']['z'], 0)

    two_copies = {(a1, a2, 1-a1, 1-a2, a1, a2): F(1,4) for a1, a2 in product(range(2), repeat=2)}
    assert independent(two_copies, (4,), (5,))
    for auxiliary in (4, 5):
        assert sorted(marginal(given(two_copies, auxiliary, 0), (0,1)).values()) == [F(1,2), F(1,2)]
        assert sorted(marginal(given(two_copies, auxiliary, 1), (0,1)).values()) == [F(1,2), F(1,2)]
        close(mi(two_copies, (0,1), (2,3), (auxiliary,)), 1.0)
    out['stabilized_two_copy_witness'] = ['1/2', '1/2', '0']
    out['ordinary_midpoint_lower_bound'] = 1/(128*log(2))
    return out


def check_proof_identities(samples):
    rng = random.Random(261204559)
    minimum_slack = float('inf')
    for trial in range(samples):
        m, n = 2+trial%5, 2+(trial//5)%5
        table = {}
        for bit in (0, 1):
            weights = [rng.randrange(10) for _ in range(m*n)]
            weights[rng.randrange(m*n)] += 1
            for at, w in enumerate(weights):
                table[(bit, at//n, at%n)] = F(w, 2*sum(weights))
        a, c, d = (0,), (1,), (2,)
        assert marginal(table, a) == {(0,): F(1,2), (1,): F(1,2)}
        by_a = [given(table, 0, b) for b in (0, 1)]
        u0, u1 = (marginal(t, c) for t in by_a)
        v0, v1 = (marginal(t, d) for t in by_a)
        ec = {i for i in range(m) if u1[(i,)] > u0[(i,)]}
        ed = {j for j in range(n) if v1[(j,)] > v0[(j,)]}
        dc = sum(u1[(i,)]-u0[(i,)] for i in ec)
        dd = sum(v1[(j,)]-v0[(j,)] for j in ed)
        coarsened = defaultdict(F)
        for (b, i, j), p in table.items():
            coarsened[b, int(i in ec), int(j in ed)] += p
        wx = sum(p for (_, i, _), p in coarsened.items() if i)
        wy = sum(p for (_, _, j), p in coarsened.items() if j)
        wxy = sum(p for (_, i, j), p in coarsened.items() if i and j)
        conditional_covariance = F(0)
        for b in (0, 1):
            cond_x = 2*sum(p for (b0, i, _), p in coarsened.items() if b0 == b and i)
            cond_y = 2*sum(p for (b0, _, j), p in coarsened.items() if b0 == b and j)
            cond_xy = 2*coarsened[b, 1, 1]
            conditional_covariance += (cond_xy-cond_x*cond_y)/2
        assert wxy-wx*wy-conditional_covariance == dc*dd/4
        x, y = conditional(table, a, c), conditional(table, a, d)
        z, t = mi(table, c, d), mi(table, c, d, a)
        close(x+y+z-1, conditional(table, a, c+d)+t)
        assert 1-x <= dc+2e-12 and 1-y <= dd+2e-12
        slack = 4*log(2)*(x+y+2*z-1)-(1-x)**2*(1-y)**2
        minimum_slack = min(minimum_slack, slack)
        assert slack >= -2e-12
    return dict(samples=samples, minimum_floating_slack=minimum_slack, covariance_identity='exact rational')


def check_saved_witnesses(path):
    data = json.loads(path.read_text())
    extremes = {'independent': 0.0, 'dependent': 0.0}
    for result in data['results']:
        m, n = result['m'], result['n']
        witness = result['best']
        table = {(b,i,j): witness['law'][b][i*n+j] for b,i,j in product(range(2), range(m), range(n))}
        assert min(table.values()) >= 0
        for p in marginal(table, (0,)).values():
            close(p, 0.5)
        for marginal_key in ((1,), (2,)):
            assert all(p > 0 for p in marginal(table, marginal_key).values())
        close(witness['x'], conditional(table, (0,), (1,)))
        close(witness['y'], conditional(table, (0,), (2,)))
        close(witness['z'], mi(table, (1,), (2,)))
        mode = result['mode']
        extremes[mode] = min(extremes[mode], witness['residual'])
    return dict(saved_witnesses=len(data['results']), minimum_residual_by_mode=extremes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--search', type=Path)
    parser.add_argument('--samples', type=int, default=250)
    args = parser.parse_args()
    result = dict(controls=source_controls(), diagnostics=check_proof_identities(args.samples))
    if args.search is not None:
        result['search_witnesses'] = check_saved_witnesses(args.search)
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
