"""Exact finite-block FLS transcript search over prime fields."""
import argparse
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
import json
from time import process_time


def basis(rows, q, d):
    pivots = {}
    for row in rows:
        row = list(row)
        for j in sorted(pivots):
            if row[j]:
                c = row[j]
                row = [(x - c*y) % q for x, y in zip(row, pivots[j])]
        j = next((i for i in range(d) if row[i]), None)
        if j is not None:
            c = pow(row[j], -1, q)
            pivots[j] = tuple(x*c % q for x in row)
    keys = sorted(pivots)
    for k in reversed(keys):
        for j in keys:
            if j >= k:
                break
            c = pivots[j][k]
            if c:
                pivots[j] = tuple((x-c*y) % q for x, y in zip(pivots[j], pivots[k]))
    return tuple(pivots[j] for j in keys)


def orth(rows, q, d):
    rows = basis(rows, q, d)
    pivots = [next(i for i, x in enumerate(row) if x) for row in rows]
    return tuple(tuple(int(j == i) if j not in pivots else
                       -rows[pivots.index(j)][i] % q for j in range(d))
                 for i in range(d) if i not in pivots)


def meet(left, right, q, d):
    return orth(orth(left, q, d) + orth(right, q, d), q, d)


def subspaces(rows, q):
    """Enumerate all subspaces by RREF in coordinates of an independent basis."""
    k = len(rows)
    d = len(rows[0]) if rows else 0
    for r in range(k + 1):
        for pivots in combinations(range(k), r):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p + 1, k) if j not in pivots]
            for values in product(range(q), repeat=len(free)):
                matrix = [[0] * k for _ in pivots]
                for i, j in enumerate(pivots):
                    matrix[i][j] = 1
                for (i, j), x in zip(free, values):
                    matrix[i][j] = x
                yield tuple(tuple(sum(row[i]*rows[i][j] for i in range(k)) % q
                                  for j in range(d)) for row in matrix)


def coord(d, *positions):
    return tuple(tuple(int(i == j) for i in range(d)) for j in positions)


def partitions(items):
    if not items:
        yield ()
        return
    first, *rest = items
    for part in partitions(rest):
        yield ((first,),) + part
        for i, block in enumerate(part):
            yield part[:i] + ((first,) + block,) + part[i+1:]


def private_capacity(users, given, q, d):
    """All-active conditional MMI, equal to H(joint|given) minus CO LP."""
    cond_dim = lambda rows: len(basis(rows + given, q, d)) - len(given)
    total = cond_dim(sum(users, ()))
    return min(Fraction(sum(cond_dim(sum((users[i] for i in block), ()))
                            for block in part) - total, len(part) - 1)
               for part in partitions(range(len(users))) if len(part) > 1)


def finite_block(users, eve, q, d):
    """Exact optimum for deterministic F_q-linear discussion and perfect key."""
    dim = lambda rows: len(basis(rows, q, d))
    h = d - len(eve)
    key_size = -1
    leakage = d + 1
    examined = 0
    attainable = 0
    pareto = {}
    for talk in subspaces(coord(d, *range(d)), q):
        examined += 1
        local = [meet(talk, u, q, d) for u in users]
        if dim(sum(local, ())) != len(talk):
            continue
        attainable += 1
        views = [basis(u + talk, q, d) for u in users]
        outside = dim(talk + eve)
        if all(len(view) == d for view in views):
            leak = outside - len(eve)
            if (leak not in pareto or len(talk) < pareto[leak]):
                pareto[leak] = len(talk)
            if leak < leakage:
                leakage = leak
                best_talk = local
        shared = reduce(lambda left, right: meet(left, right, q, d), views)
        size = dim(shared + talk + eve) - outside
        if size > key_size:
            key_size = size
            best_key_talk = local
            best_key = []
            space = basis(talk + eve, q, d)
            for row in shared:
                enlarged = basis(space + (row,), q, d)
                if len(enlarged) > len(space):
                    best_key.append(row)
                    space = enlarged
    assert h - leakage == key_size
    return dict(subspaces=examined, local_transcripts=attainable,
                leakage=leakage, key=key_size, omniscience=best_talk,
                key_transcript=best_key_talk, key_vectors=best_key, tradeoff=pareto)


def blocks(rows, n, d):
    return tuple((0,)*(i*d) + row + (0,)*((n-i-1)*d)
                 for i in range(n) for row in rows)


def fixture(name, q):
    if name == 'paper1':
        return (coord(4, 0, 1, 2), coord(4, 1, 2, 3)), ((0,1,1,0),(1,0,0,1)), 4
    if name == 'paper2':
        return (coord(5, 0, 1), coord(5, 0, 1, 2, 3), coord(5, 3),
                coord(5, 2, 4), coord(5, 4)), ((1,1,0,0,0),(0,1,1,0,1)), 5
    if name == 'triangle':
        return (coord(3, 1, 2), coord(3, 0, 2), coord(3, 0, 1)), ((1,1,1),), 3
    if name == 'cycle4':
        return (coord(4, 0, 3), coord(4, 0, 1), coord(4, 1, 2),
                coord(4, 2, 3)), ((1,1,1,1),), 4
    if name == 'xor3':
        return (coord(2, 0), coord(2, 1), ((1,1),)), ((1,q-1),), 2
    if name == 'complements4':
        return tuple(coord(4, *(set(range(4)) - {i})) for i in range(4)), ((1,1,1,1),), 4
    if name == 'mixed3':
        # A non-distributive three-line component plus a triangle sharing one edge.
        return (coord(4, 0, 2, 3), coord(4, 1, 2), coord(4, 3) + ((1,1,0,0),)), (
            (1,0,1,1),), 4
    raise ValueError(name)


def verify_witness(users, eve, talk, q, d):
    dim = lambda rows: len(basis(rows, q, d))
    assert all(dim(u + f) == dim(u) for u, f in zip(users, talk, strict=True))
    public = sum(talk, ())
    assert all(dim(u + public) == d for u in users)
    return dim(public + eve) - dim(eve)


def analyze(name, q, n):
    users, eve, d = fixture(name, q)
    eve = basis(eve, q, d)
    local_eve = basis(sum((meet(u, eve, q, d) for u in users), ()), q, d)
    cs = private_capacity(users, (), q, d)
    cp = private_capacity(users, eve, q, d)
    cp_local = private_capacity(users, local_eve, q, d)
    upper = min((private_capacity(users, basis(g, q, d), q, d), g)
                for g in subspaces(eve, q))
    started = process_time()
    finite = finite_block(tuple(blocks(u, n, d) for u in users),
                          blocks(eve, n, d), q, n*d)
    result = dict(name=name, q=q, n=n, d=d, users=users, eve=eve,
                  conditional_entropy=d-len(eve), local_eve=local_eve,
                  CS=str(cs), CP=str(cp), CP_local=str(cp_local),
                  linear_degradation_upper=str(upper[0]), degradation=upper[1],
                  finite=finite, cpu_seconds=round(process_time()-started, 6))
    if name == 'paper1':
        assert q == 2 and n == 1
        cw = private_capacity(users, meet(users[0], eve, q, d), q, d)
        assert cw == finite['key'] == 1 and cs == cp == 2 and finite['leakage'] == 1
        result.update(CW_formula=str(cw), RL_formula=int(d-len(eve)-cw))
    if name == 'paper2':
        assert q == 2 and n == 1
        cw = min(len(edge) - len(meet(edge, eve, q, d))
                 for edge in [coord(5, 0, 1)] + [coord(5, i) for i in range(2, 5)])
        assert d-len(eve) == 3 and cw == 1 and finite['key'] == 0
        # Two copies, stored sample-major. Multiplication by a primitive GF(4)
        # element has matrix [[1,1],[1,0]] over GF(2).
        talk = (
            ((1,1,0,0,0,0,0,0,0,0), (0,0,0,0,0,1,1,0,0,0)),
            ((0,1,1,0,0,0,0,1,0,0), (0,0,1,0,0,0,1,0,0,0),
             (0,0,1,1,0,0,0,0,0,0), (0,0,0,0,0,0,0,1,1,0)),
            (),
            ((0,0,0,0,1,0,0,1,0,0), (0,0,1,0,0,0,0,1,0,1)),
            (),
        )
        check = verify_witness(tuple(blocks(u, 2, d) for u in users),
                               blocks(eve, 2, d), talk, q, 2*d)
        assert check == 4 == 2*(d-len(eve)-cw)
        result.update(CW_formula=cw, RL_formula=d-len(eve)-cw,
                      two_block_talk=talk, two_block_leakage=check)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixture')
    parser.add_argument('q', type=int, choices=(2, 3))
    parser.add_argument('n', type=int, choices=(1, 2))
    args = parser.parse_args()
    print(json.dumps(analyze(args.fixture, args.q, args.n), default=str, sort_keys=True))


if __name__ == '__main__':
    main()
