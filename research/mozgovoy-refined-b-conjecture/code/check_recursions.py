"""Cross-check the homogeneous Chapuy–Dołęga and Kanunnikov–Vassilieva recursions."""
import argparse
from collections import Counter
from functools import cache
from pathlib import Path
import json
import time


def merge(left, right):
    return tuple(sorted(left + right, reverse=True))


def marginals(maximum):
    """Corollary 3.11 for k=1, with alpha replaced by e in the join.

    Keys carry total size, root face size, other face sizes, non-root
    white vertex sizes, dark vertex count, and the b and e exponents.
    """
    rooted, result = {}, {}
    for n in range(1, maximum + 1):
        output = Counter()
        for m in range(1, n+1):
            states = {(m, 0, (), (), 0, 0, 0): 1}
            for _ in range(m):
                next_states = Counter()
                for (size, d, p, q, length, br, es), count in states.items():
                    # u and the twist term, followed by Y+.
                    next_states[size, d+1, p, q, length+1, br, es] += count
                    if d:
                        next_states[size, d+1, p, q, length, br+1, es] += d*count
                    # Split the marked face, or join it to an ordinary face.
                    for j in range(1, d+1):
                        next_states[size, d-j+1, merge(p, (j,)), q, length, br, es] += count
                    for j, multiplicity in Counter(p).items():
                        pos = p.index(j)
                        next_states[size, d+j+1, p[:pos] + p[pos+1:], q,
                                    length, br, es+1] += j*multiplicity*count
                    # Attach a dual connected object. Its restored root face was
                    # omitted in the dual H^[i], so it is absorbed into this y.
                    for r in range(1, n-size+1):
                        for i in range(1, r+1):
                            for (a, v, w, l0, br0, es0), child in rooted[r, i].items():
                                next_states[size+r, d+i+1, merge(p, w), merge(q, (a,) + v),
                                            length+l0, br+br0, es+es0] += count*child
                states = next_states

            fixed = Counter()
            for (size, d, p, q, length, br, es), count in states.items():
                if size != n:
                    continue
                faces = merge(p, (d,))
                fixed[d, p, q, length, br, es] += count
                output[faces, merge(q, (m,)), length, br, es] += count
                assert d > 0 and sum(faces) == sum(q)+m == n
                assert br + 2*es == n + 2 - len(faces) - len(q) - 1 - length
            rooted[n, m] = fixed
        result[n] = output
    return result


@cache
def two_cycles(target, distinguished=0):
    """Kanunnikov–Vassilieva Theorem 2 with weights b, 1, e."""
    if target == (1,):
        return {(0, 0): 1}
    r = target[distinguished]
    rest = target[:distinguished] + target[distinguished+1:]
    terms = Counter()
    if r > 1:
        for (i, j), c in two_cycles(merge(rest, (r-1,))).items():
            terms[i+1, j] += (r-1)*c
    for a in range(1, r-1):
        for power, c in two_cycles(merge(rest, (a, r-1-a))).items():
            terms[power] += c
    for k, s in enumerate(rest):
        reduced = merge(rest[:k] + rest[k+1:], (r+s-1,))
        for (i, j), c in two_cycles(reduced).items():
            terms[i, j+1] += s*c
    return terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--data", type=Path, default=Path("data"))
    args = parser.parse_args()
    start = time.monotonic()
    derived = marginals(args.max_n)
    total_pairs = 0
    total_ordered_marginals = 0
    for n, actual in derived.items():
        expected = Counter()
        num_check = 0
        with (args.data / f"n{n}.jsonl").open() as file:
            summary = json.loads(next(file))
            for line in file:
                family, parts, terms = json.loads(line)
                parts = tuple(map(tuple, parts))
                if family == "h":
                    # The input table quotients by all permutations. Restore
                    # them before summing over the third partition's length.
                    a, b, c = parts
                    for p, q, r in {(a,b,c), (a,c,b), (b,a,c),
                                    (b,c,a), (c,a,b), (c,b,a)}:
                        for br, es, coeff in terms:
                            expected[p, q, len(r), br, es] += coeff
                elif parts[0] == parts[1] == (n,):
                    target = parts[2]
                    coefficients = {(i, j): c for i, j, c in terms}
                    for m in range(len(target)):
                        assert two_cycles(target, m) == coefficients
                    num_check += 1
        assert actual == expected, n
        assert num_check == summary["partitions"]
        total_pairs += num_check
        total_ordered_marginals += n * summary["partitions"]**2
        print(f"n={n}: all {n * summary['partitions']**2} ordered marginals, "
              f"{num_check} two-cycle cup entries, {len(actual)} nonzero marginal monomials")
    print(f"PASS: {total_ordered_marginals} ordered marginals and {total_pairs} "
          f"two-cycle cup entries in {time.monotonic() - start:.3f} s")


if __name__ == "__main__":
    main()
