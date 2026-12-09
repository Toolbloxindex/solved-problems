"""Cross-check witnesses by state enumeration and solve small nonlinear trees."""
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
from time import process_time

from probe import blocks, fixture


def states(q, d):
    return tuple(product(range(q), repeat=d))


def observe(state, rows, q):
    return tuple(sum(a*b for a, b in zip(row, state, strict=True)) % q for row in rows)


def replay_linear(users, eve, senders, q, d):
    records = [(tuple(observe(x, u, q) for u in users),
                observe(x, eve, q), tuple(observe(x, f, q) for f in senders))
               for x in states(q, d)]
    for i in range(len(users)):
        assert len({(z[i], f[i]) for z, _, f in records}) == len({z[i] for z, _, _ in records})
        assert len({(z[i], f) for z, _, f in records}) == len(records)
    cosets = Counter((w, f) for _, w, f in records)
    sizes = set(cosets.values())
    assert len(sizes) == 1
    residual = sizes.pop()
    full = len(records) // len({w for _, w, _ in records})
    leak = 0
    while full > residual:
        assert full % q == 0
        full //= q
        leak += 1
    assert full == residual
    return dict(states=len(records), residual_fiber_size=residual, leakage_symbols=leak)


def nonlinear(q, d, users, eve):
    """Maximize conditional entropy left on perfect deterministic omniscience.

    Each branch splits states using a binary function of one user's local
    observation. A multiway public message can be refined into binary splits.
    With N equiprobable inputs, the entropy is log2(integer score)/N.
    """
    base = states(q, d)
    labels = [tuple(observe(x, rows, q) for x in base) for rows in users]
    eves = tuple(observe(x, eve, q) for x in base)
    local_fibers = []
    for label in labels:
        masks = {}
        for i, value in enumerate(label):
            masks[value] = masks.get(value, 0) | 1 << i
        local_fibers.append(tuple(masks.values()))

    def indices(mask):
        return tuple(i for i in range(len(base)) if mask & (1 << i))

    @cache
    def solve(mask):
        members = indices(mask)
        if all(len({label[i] for i in members}) == len(members) for label in labels):
            score = 1
            for count in Counter(eves[i] for i in members).values():
                score *= count**count
            return score, ('leaf', members)
        best = 0
        tree = None
        seen = set()
        for user, partition in enumerate(local_fibers):
            fibers = [mask & fiber for fiber in partition if mask & fiber]
            if len(fibers) < 2:
                continue
            splits = [fibers[0]]
            for fiber in fibers[1:]:
                splits += [left | fiber for left in splits]
            for left in splits:
                right = mask ^ left
                if not right or min(left, right) in seen:
                    continue
                seen.add(min(left, right))
                left_score, left_tree = solve(left)
                right_score, right_tree = solve(right)
                score = left_score * right_score
                if score > best:
                    best = score
                    left_values = sorted({labels[user][i] for i in indices(left)})
                    tree = (user, left_values, left_tree, right_tree)
        assert tree is not None
        return best, tree

    start = process_time()
    score, tree = solve((1 << len(base))-1)

    def verify(node, members):
        user, *rest = node
        if user == 'leaf':
            assert tuple(members) == rest[0]
            assert all(len({label[i] for i in members}) == len(members) for label in labels)
            return list(Counter(eves[i] for i in members).values())
        values, left, right = rest
        return (verify(left, [i for i in members if labels[user][i] in values])
                + verify(right, [i for i in members if labels[user][i] not in values]))

    counts = Counter(verify(tree, list(range(len(base)))))
    product_score = 1
    for size, number in counts.items():
        product_score *= size**(size*number)
    assert score == product_score
    return dict(score=score, leaf_eve_sizes=counts, tree=tree, points=len(base),
                subproblems=solve.cache_info().currsize, cpu_seconds=process_time()-start)


def four_user_witness(q):
    # The kernel for user i is coordinate i of a four-dimensional transcript.
    # The 3-dimensional Eve subspace is the zero-sum subspace in these coordinates.
    messages = []
    for sender in range(4):
        row = tuple((int(sender == sample) -
                     int(missing < 3 and missing == sample)) % q
                    for sample in range(3) for missing in range(4))
        messages.append((row,))
    return tuple(messages)


def main():
    directory = Path(__file__).resolve().parents[1] / 'data'
    rows = [json.loads(line) for line in (directory / 'linear.jsonl').read_text().splitlines()]
    result = {'linear': [], 'nonlinear': []}
    for row in rows:
        name, q, n, d = (row[k] for k in ('name', 'q', 'n', 'd'))
        u, w, _ = fixture(name, q)
        f = tuple(tuple(tuple(v) for v in group) for group in row['finite']['omniscience'])
        check = replay_linear(tuple(blocks(x, n, d) for x in u), blocks(w, n, d), f, q, n*d)
        assert check['leakage_symbols'] == row['finite']['leakage']
        result['linear'].append(dict(name=name, q=q, n=n, **check))
        if name == 'paper2':
            check = replay_linear(tuple(blocks(x, 2, d) for x in u), blocks(w, 2, d),
                                  row['two_block_talk'], q, 2*d)
            assert check['leakage_symbols'] == 4
            result['linear'].append(dict(name=name, q=q, n=2, **check))
    for q in (2, 3):
        u, w, d = fixture('complements4', q)
        f = four_user_witness(q)
        check = replay_linear(tuple(blocks(x, 3, d) for x in u), blocks(w, 3, d), f, q, 3*d)
        assert check['leakage_symbols'] == 1
        result['linear'].append(dict(name='complements4', q=q, n=3, messages=f, **check))
    for name, q in [('triangle', 2), ('cycle4', 2), ('complements4', 2),
                    ('mixed3', 2), ('xor3', 3)]:
        u, w, d = fixture(name, q)
        cert = nonlinear(q, d, u, w)
        if (name, q) == ('xor3', 3):
            assert cert['score'] == 4 and cert['leaf_eve_sizes'] == {1: 7, 2: 1}
        result['nonlinear'].append(dict(name=name, q=q, **cert))
    (directory / 'replay.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print('Checked', len(result['linear']), 'linear witnesses and',
          len(result['nonlinear']), 'nonlinear optima.')


if __name__ == '__main__':
    main()
