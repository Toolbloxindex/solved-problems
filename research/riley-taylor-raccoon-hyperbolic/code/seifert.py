"""Screen one- and two-core Seifert links using exact necessary invariants."""

import json
from itertools import product
from math import comb, gcd

from diagram import Shadow, braid, determinant
from independent import read_witnesses
from screen import component_diagrams, linking_numbers, unit_key


def one_core_determinants(p, q, k):
    # Boyer–Gordon–Hu, Proposition 5.9, with t=-1 and all orientation choices.
    values = set()
    for w, epsilon in product(range(k, -1, -2), (-1, 1)):
        odd = (w*q + epsilon) % 2
        power = 2 if (odd*p) % 2 else 0
        series = p % 2 if odd else p
        values.add(2 * power**(k - 1) * series)
    return values


def two_core_determinants(p, q, k):
    # Boyer–Gordon–Hu, Proposition 5.11.
    return {2**(k + 1)} if (k*p*q + p + q) % 2 else {0}


def torus_knot_key(p, q):
    if min(p, q) == 1:
        return unit_key({0: 1})
    p, q = sorted((p, q))
    mate, signs = braid(p, list(range(1, p))*q)
    return unit_key(Shadow(mate).bracket(signs))


def classify(shadow, over, centers):
    components = len(shadow.components())
    links = linking_numbers(shadow, over)
    alt = tuple(o ^ (v in centers) for v, o in enumerate(over))
    det = determinant(*shadow.tait(alt), sum(1 << v for v in centers))
    if components == 1 or 0 in links:
        return dict(links=links, det=det, determinant_matches=[], matches=[])
    observed = None
    det_matches = []
    matches = []
    for cores in (1, 2):
        k = components - cores
        if not k:
            # The two-core link with no regular fibers is Hopf.
            continue
        for p in range(1, max(links) + 1):
            # With one core and one regular unknot at p=1, the determinant and
            # component test are independent of q, so q=1 covers all q.
            q_limit = max(links) if cores == 2 or k >= 2 else (1 if p == 1 else shadow.n)
            for q in range(1, q_limit + 1):
                if gcd(p, q) != 1:
                    continue
                expected = [p*q] * comb(k, 2) + [p] * k
                if cores == 2:
                    expected += [1] + [q] * k
                if links != sorted(expected):
                    continue
                values = (one_core_determinants if cores == 1 else two_core_determinants)(p, q, k)
                if det not in values:
                    continue
                # A regular component has crossing number c(T(p,q)) and this
                # cannot exceed the number of self-crossings in its diagram.
                crossing = max(p, q) * (min(p, q) - 1)
                if crossing > shadow.n:
                    continue
                det_matches.append([cores, p, q, k])
                if observed is None:
                    observed = [sub.bracket(signs) if sub else {0: 1}
                                for sub, signs in component_diagrams(shadow, over)]
                expected_components = sorted([unit_key({0: 1})] * cores + [torus_knot_key(p, q)] * k)
                if sorted(map(unit_key, observed)) == expected_components:
                    matches.append([cores, p, q, k])
    return dict(links=links, det=det, determinant_matches=det_matches,
                component_brackets=observed, matches=matches)


if __name__ == "__main__":
    for index, mate, mask, mirror in read_witnesses("data/scan-17.witnesses"):
        shadow = Shadow(mate)
        centers = [v for v in range(shadow.n) if mask & (1 << v)]
        over = tuple(o ^ mirror ^ (v in centers) for v, o in enumerate(shadow.alternating()))
        result = classify(shadow, over, centers)
        print(json.dumps(dict(map=index, mask=mask, mirror=mirror, **result), sort_keys=True))
