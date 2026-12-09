"""Exact finite-field reductions for the two CVZ presentations.

Spins in this file are doubled. Monomials are words over A, B and D.
"""

import argparse
from collections import Counter
import heapq
from itertools import product
import json
import resource
import time


CASES = ((1, 1, 1), (2, 2, 2), (3, 1, 1), (2, 2, 1), (3, 3, 3), (4, 3, 2))


def couple(a, b):
    return range(abs(a - b), a + b + 1, 2)


def multiplicities(spins):
    a, b, c = spins
    coupled = Counter(k for j in couple(a, b) for k in couple(j, c))
    weights = Counter(map(sum, product(*(range(-n, n + 1, 2) for n in spins))))
    differences = {
        k: weights[k] - weights[k + 2]
        for k in range(sum(spins) % 2, sum(spins) + 1, 2)
        if weights[k] > weights[k + 2]
    }
    if coupled != differences:
        raise ArithmeticError((spins, coupled, differences))
    return dict(sorted(coupled.items()))


def add(p, *summands):
    result = {}
    for coefficient, poly in summands:
        for word, value in poly.items():
            entry = (result.get(word, 0) + coefficient * value) % p
            if entry:
                result[word] = entry
            else:
                result.pop(word, None)
    return result


def multiply(p, left, right):
    result = {}
    for x, u in left.items():
        for y, v in right.items():
            word = x + y
            entry = (result.get(word, 0) + u * v) % p
            if entry:
                result[word] = entry
            else:
                result.pop(word, None)
    return result


def spectral(p, element, roots):
    result = {"": 1}
    for root in sorted(set(roots)):
        result = multiply(p, result, add(p, (1, element), (-root, {"": 1})))
    return result


def difference_signature(a, b):
    return () if a == b else ((a, 1), (b, -1))


def presentation(spins, k, p, q, definition):
    chi = lambda j: (pow(q, j + 1, p) + pow(q, -j - 1, p)) % p
    allowed_totals = multiplicities(spins)
    if len(set(map(chi, allowed_totals))) != len(allowed_totals):
        raise ArithmeticError("non-distinct total roots")
    alpha = [chi(j) for j in spins]
    x, y, z = alpha
    total = chi(k)
    a, b, c = x * y + z * total, y * z + x * total, x * z + y * total
    inverse = pow(q, -1, p)
    delta = (q**2 - inverse**2) % p
    t = (q + inverse) % p
    inverse_t = pow(t, -1, p)
    inverse_delta = pow(delta, -1, p)
    one = {"": 1}

    rels = [
        add(p, (delta, {first: 1}), (q, {second + third: 1}),
            (-inverse, {third + second: 1}), (-delta * const * inverse_t, one))
        for first, second, third, const in (("A", "B", "D", a),
                                             ("B", "D", "A", b),
                                             ("D", "A", "B", c))
    ]
    reflected = add(p, (c * inverse_t, one),
                    (-q * inverse_delta, {"BA": 1}), (inverse * inverse_delta, {"AB": 1}))
    for elements, (first, second, third) in (
        (({"A": 1},), (0, 1, 2)),
        (({"B": 1},), (1, 2, 0)),
        (({"D": 1}, reflected), (0, 2, 1)),
    ):
        pair = tuple(couple(spins[first], spins[second]))
        if definition == 2:
            allowed = [j for j in pair if k in couple(j, spins[third])]
        else:
            signatures = {
                difference_signature(total_spin, j)
                for j in pair for total_spin in couple(j, spins[third])
            }
            allowed = [j for j in pair if difference_signature(k, j) in signatures]
            specialized = {
                (chi(total_spin) - chi(j)) % p
                for j in pair for total_spin in couple(j, spins[third])
            }
            if allowed != [j for j in pair if (chi(k) - chi(j)) % p in specialized]:
                raise ArithmeticError("new spectral collision at specialization")
        if len(set(map(chi, pair))) != len(pair):
            raise ArithmeticError("non-distinct pair roots")
        rels.extend(spectral(p, element, map(chi, allowed)) for element in elements)
    if definition == 1:
        omega = sum(entry**2 for entry in alpha) + total**2 + x*y*z*total - t**2
        rels.append(add(p, (q*a, {"A": 1}), (inverse*b, {"B": 1}), (q*c, {"D": 1}),
                        (-q*q, {"AA": 1, "DD": 1}), (-inverse*inverse, {"BB": 1}),
                        (-q, {"ABD": 1}), (-omega, one)))
    return rels


def order(word):
    return len(word), word


def reduce_poly(p, poly, rules):
    work = poly.copy()
    normal = {}
    while work:
        word = max(work, key=order)
        coefficient = work.pop(word)
        for leading, tail in rules:
            index = word.find(leading)
            if index >= 0:
                prefix = word[:index]
                suffix = word[index + len(leading):]
                work = add(p, (1, work),
                           (-coefficient, {prefix + sub + suffix: value for sub, value in tail.items()}))
                break
        else:
            normal[word] = coefficient
    return normal


def ambiguities(first, second):
    for offset in range(1 - len(second), len(first)):
        start = min(0, offset)
        end = max(len(first), offset + len(second))
        first_at, second_at = -start, offset - start
        letters = [""] * (end - start)
        letters[first_at:first_at + len(first)] = first
        overlap = letters[second_at:second_at + len(second)]
        if any(old and old != new for old, new in zip(overlap, second)):
            continue
        letters[second_at:second_at + len(second)] = second
        yield "".join(letters), first_at, second_at


def complete(p, rels, degree_cap):
    rules = []
    queue = []
    processed = 0

    def insert(relation):
        normal = reduce_poly(p, relation, rules)
        if not normal:
            return
        leading = max(normal, key=order)
        inverse = pow(normal.pop(leading), -1, p)
        tail = add(p, (inverse, normal))
        index = len(rules)
        rules.append((leading, tail))
        for prior, (old, _) in enumerate(rules):
            for word, at_new, at_old in ambiguities(leading, old):
                if (prior, at_old) != (index, at_new):
                    heapq.heappush(queue, (order(word), index, at_new, prior, at_old))

    for relation in sorted(rels, key=lambda g: order(max(g, key=order))):
        insert(relation)
    while queue and queue[0][0][0] <= degree_cap:
        (_, word), first, at_first, second, at_second = heapq.heappop(queue)
        processed += 1
        left, left_tail = rules[first]
        right, right_tail = rules[second]
        insert(add(p, (1, {word[:at_first] + sub + word[at_first + len(left):]: value
                           for sub, value in left_tail.items()}),
                      (-1, {word[:at_second] + sub + word[at_second + len(right):]: value
                            for sub, value in right_tail.items()})))
    return rules, processed, len(queue)


def normal_words(rules, cap):
    leading = [word for word, _ in rules]
    frontier = [""] if "" not in leading else []
    result = []
    while frontier:
        result.extend(frontier)
        if len(frontier[0]) >= cap:
            return None
        frontier = [candidate for word in frontier for letter in "ABD"
                    if not any(pattern in (candidate := word + letter) for pattern in leading)]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, default=1000000007)
    parser.add_argument("--q", type=int, default=2)
    parser.add_argument("--degree", type=int, default=12)
    parser.add_argument("--spins", nargs=3, type=int)
    args = parser.parse_args()
    for spins in [args.spins] if args.spins else CASES:
        started = time.process_time()
        counts = multiplicities(spins)
        print(json.dumps({"spins": spins, "multiplicities": counts,
                          "dimension": sum(d*d for d in counts.values()),
                          "reproduction_cpu_seconds": time.process_time() - started}), flush=True)
        for definition in (1, 2):
            for k, count in counts.items():
                started = time.process_time()
                rels = presentation(spins, k, args.prime, args.q, definition)
                rules, processed, pending = complete(args.prime, rels, args.degree)
                words = normal_words(rules, args.degree)
                print(json.dumps({
                    "spins": spins, "definition": definition, "total_spin": k,
                    "expected": count**2, "p": args.prime, "q": args.q,
                    "critical_pairs": processed, "pending_pairs": pending,
                    "rules": len(rules), "normal_words": words,
                    "cpu_seconds": time.process_time() - started,
                    "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                }), flush=True)


if __name__ == "__main__":
    main()
