"""Exact character and small boundary controls for the all-length proof."""

from itertools import permutations, product


def fixed(sigma):
    return sum(i == j for i, j in enumerate(sigma))


def trace_control():
    group = tuple(permutations(range(5)))
    identity = sum((fixed(sigma) - 1) ** 11 for sigma in group)
    rotation = sum(fixed(tuple(power(sigma, i, 11) for i in range(5))) - 1 for sigma in group)
    reflection = sum((fixed(sigma) - 1) *
                     (fixed(tuple(sigma[sigma[i]] for i in range(5))) - 1) ** 5
                     for sigma in group)
    assert (identity, rotation, reflection) == (4214760, 0, 24600)
    invariant_rank, remainder = divmod(identity + 10 * rotation + 11 * reflection, 120 * 22)
    assert (invariant_rank, remainder) == (1699, 0)
    print(f"C11 trace components {identity} {rotation} {reflection}; dimension {invariant_rank}")


def power(sigma, i, exponent):
    for _ in range(exponent):
        i = sigma[i]
    return i


def values_from_prefix(p):
    return tuple((p[(i + 1) % len(p)] - p[i]) % 5 for i in range(len(p)))


def prefixes(s):
    previous = 0
    for value in s:
        yield previous
        previous = (previous + value) % 5
    assert previous == 0


def extension(s, ignored_position=None):
    for start in range(5):
        edge = start
        for i, value in enumerate(s):
            if i != ignored_position and edge == 0:
                break
            edge = (edge + value) % 5
        else:
            assert edge == start
            return True
    return False


def partitions(points):
    if not points:
        yield ()
        return
    i, *rest = points
    for tail in partitions(rest):
        yield ((i,), *tail)
        for j, block in enumerate(tail):
            yield (*tail[:j], (i, *block), *tail[j + 1:])


def incidence(s, partition):
    return int(all(sum(s[i] for i in block) % 5 == 0 for block in partition))


def merge_control():
    contractions = comparisons = zero_merges = 0
    for length in range(4, 8):
        shorter_partitions = [p for p in partitions(range(length - 1))
                              if all(len(b) >= 2 for b in p)]
        for rest in product(range(1, 5), repeat=length - 1):
            last = -sum(rest) % 5
            if not last:
                continue
            s = (last, *rest)
            p = tuple(prefixes(s))
            good = extension(s)
            assert good == (len(set(p)) < 5)
            for position in range(length):
                assert extension(s, position) == (good or p.count(p[position]) == 1)
                contractions += 1
                t = s[position - 1:] + s[:position - 1] if position else s[-1:] + s[:-1]
                merged = (sum(t[:2]) % 5, *t[2:])
                zero_merges += merged[0] == 0
                if merged[0]:
                    assert extension(merged) == extension(s, position)
                for partition in shorter_partitions:
                    expanded = tuple(tuple(j for i in block for j in ((0, 1) if i == 0 else (i + 1,)))
                                     for block in partition)
                    separated = tuple(tuple(i for i in block if i >= 2) for block in expanded)
                    separated = ((0, 1), *(block for block in separated if block))
                    actual = incidence(merged, partition) if merged[0] else 0
                    assert actual == incidence(t, expanded) - incidence(t, separated)
                    comparisons += 1
    p = (0, 1, 4, 1, 2, 3, 0, 1, 0, 1, 0, 1)
    s = values_from_prefix(p)
    assert not extension(s) and extension(s, 2) and (s[1] + s[2]) % 5 == 0
    print(f"{contractions} contraction classifications, {zero_merges} zero merges, "
          f"{comparisons} column-difference identities; C12 zero-merge contraction control passed")


if __name__ == "__main__":
    trace_control()
    merge_control()
