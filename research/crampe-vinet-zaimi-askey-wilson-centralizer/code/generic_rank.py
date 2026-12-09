"""Bound the generic dimensions by a modular rank on a fixed PBW spanning set.

Only monic power rules and the three quadratic Askey–Wilson rules are
used to reduce words. Their leading words persist over the local ring
at the reduction q -> sample, p -> 0. See REPORT.md for the lifting proof.
"""

import argparse
from itertools import chain, product
import json
import resource
import time

from probe import CASES, add, ambiguities, multiplicities, order, presentation, reduce_poly


def base_rules(p, relations):
    rules = []
    for relation in relations[:6]:
        tail = relation.copy()
        leading = max(tail, key=order)
        coefficient = pow(tail.pop(leading), -1, p)
        rules.append((leading, add(p, (coefficient, tail))))
    inversions = {word for word, _ in rules[:3]}
    if inversions != {"BA", "DA", "DB"}:
        raise ArithmeticError(inversions)
    powers = [word for word, _ in rules[3:]]
    if any(not word or set(word) != {letter} for letter, word in zip("ABD", powers)):
        raise ArithmeticError(powers)
    return rules, [len(word) for word in powers]


def overlap_rows(p, rules):
    for first_index, (first, first_tail) in enumerate(rules):
        for second_index, (second, second_tail) in enumerate(rules[:first_index + 1]):
            for word, at_first, at_second in ambiguities(first, second):
                if first_index == second_index and at_first >= at_second:
                    continue
                yield add(p,
                          (1, {word[:at_first] + sub + word[at_first + len(first):]: value
                               for sub, value in first_tail.items()}),
                          (-1, {word[:at_second] + sub + word[at_second + len(second):]: value
                                for sub, value in second_tail.items()}))


def rank_bound(spins, k, p, q, definition, target_dimension):
    relations = presentation(spins, k, p, q, definition)
    rules, degrees = base_rules(p, relations)
    monomials = {
        "A"*a + "B"*b + "D"*d for a, b, d in product(*(range(n) for n in degrees))
    }
    pivots = {}
    basis = []
    tested = 0

    def insert(relation):
        nonlocal tested
        tested += 1
        row = reduce_poly(p, relation, rules)
        if not row.keys() <= monomials:
            raise ArithmeticError("row escaped the fixed spanning set")
        for pivot, other in pivots.items():
            coefficient = row.get(pivot, 0)
            if coefficient:
                row = add(p, (1, row), (-coefficient, other))
        if row:
            pivot = max(row, key=order)
            row = add(p, (pow(row[pivot], -1, p), row))
            pivots[pivot] = row
            basis.append(pivot)

    target_rank = len(monomials) - target_dimension
    for relation in chain(relations[6:], overlap_rows(p, rules)):
        if len(pivots) >= target_rank:
            break
        insert(relation)
    index = 0
    while index < len(basis) and len(pivots) < target_rank:
        row = pivots[basis[index]]
        index += 1
        for letter in "ABD":
            for on_left in (True, False):
                if len(pivots) == target_rank:
                    break
                insert({letter + word if on_left else word + letter: value
                        for word, value in row.items()})
    return degrees, len(monomials), len(pivots), tested, index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, default=1000000007)
    parser.add_argument("--q", type=int, default=2)
    parser.add_argument("--spins", nargs=3, type=int, action="append")
    parser.add_argument("--total-spin", type=int)
    args = parser.parse_args()
    for spins in args.spins or CASES:
        for definition in (1, 2):
            for k, count in multiplicities(spins).items():
                if args.total_spin is not None and k != args.total_spin:
                    continue
                start = time.process_time()
                degrees, columns, rank, tested, extended = rank_bound(
                    spins, k, args.prime, args.q, definition, count**2
                )
                print(json.dumps({
                    "spins": spins, "definition": definition, "total_spin": k,
                    "degrees": degrees, "columns": columns, "rank": rank,
                    "rows_tested": tested, "rows_extended": extended,
                    "upper_bound": columns-rank, "expected": count**2,
                    "p": args.prime, "q": args.q,
                    "cpu_seconds": time.process_time()-start,
                    "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                }), flush=True)


if __name__ == "__main__":
    main()
