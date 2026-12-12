#!/usr/bin/env python3
"""Optional bounded search for three-hub examples using integer transfers."""
import argparse
from collections import defaultdict
from verify_bunkbed_tiny import CASES, counts, expand, frontier, require


def states(t=(0, 1)):
    # The source and three hubs have labels 1..4. Label 0 means free.
    if len(t) == 5:
        for i in sorted(set(t)):
            for j in sorted(set(t)):
                if i > j:
                    yield t, i, j
    else:
        for k in sorted(set(t[1:]) | {len(t)}):
            yield from states(t+(k,))


def transfers(a, b):
    # Work in the quotient by swapping current+ and current- with a
    # minus sign. Equal attachments give zero. Each step represents both
    # copies of one edge, including the integer weights of the two trials.
    q = b-a
    basis = list(states())
    require(len(basis) == 68, "basis size")
    loc = {s: i for i, s in enumerate(basis)}
    matrices = {}
    for symbol in ".ABC":
        matrix = []
        for t, i, j in basis:
            col = defaultdict(int)

            def add(u, k, l, w):
                if k > l:
                    col[loc[u, k, l]] += w
                elif k < l:
                    col[loc[u, l, k]] -= w

            if symbol == ".":
                # A path step. Closing both edges gives symmetric endpoints.
                add(t, i, j, a*a)
                add(t, i, 0, a*q)
                add(t, 0, j, a*q)
            else:
                h = t["ABC".index(symbol)+2]
                # Opening both spokes puts both in the same block.
                add(t, i, j, q*q)
                for x, y, sign in ((i, j, 1), (j, i, -1)):
                    if x == 0:
                        add(t, h, y, sign*a*q)
                    else:
                        def merge(v):
                            return min(x, h) if v == max(x, h) else v
                        add(tuple(map(merge, t)), merge(x), merge(y), sign*a*q)
            matrix.append(tuple((k, v) for k, v in col.items() if v))
        matrices[symbol] = matrix
    initial = [0]*len(basis)
    initial[loc[(0, 1, 2, 3, 4), 1, 0]] = 1
    final = [int(i == 1) - int(j == 1) for t, i, j in basis]
    return initial, final, matrices


def transpose(matrix):
    out = [[] for _ in matrix]
    for i, col in enumerate(matrix):
        for j, v in col:
            out[j].append((i, v))
    return out


def step(vector, word, matrices):
    for c in word:
        result = [0]*len(vector)
        for t, column in zip(vector, matrices[c]):
            if t:
                for i, weight in column:
                    result[i] += t*weight
        vector = result
    return vector


def halves(vector, matrices, runs, reverse=False):
    # Place a path step after every site, including the last. This final
    # step just scales the terminal difference by a*b, strictly positive.
    out = defaultdict(list)

    def visit(i, v, length, doubles, code):
        if i == len(runs):
            out[length, doubles].append((code, v))
            return
        name, low, high = runs[i]
        word = name+"."
        if reverse:
            word = word[::-1]
        for j in range(high+1):
            if j >= low:
                part = f"{j}{name} " if j else ""
                visit(i+1, v, length+j, doubles+(len(name)-1)*j,
                      part+code if reverse else code+part)
            if j < high:
                v = step(v, word, matrices)
    visit(0, vector, 0, 0, "")
    return out


def scan(a, b, narrow):
    initial, final, matrices = transfers(a, b)
    reverse = {c: transpose(t) for c, t in matrices.items()}
    for name, p, q, _, _, code in CASES:
        rows = expand(code)
        d = step(initial, ".".join(rows), matrices)
        x, y = counts(frontier(rows, a, b-a))
        require(sum(t*v for t, v in zip(d, final)) == x-y, name)
    left = halves(initial, matrices, [
        ("C", 0, 2), ("AC", 6, 13), ("C", 3, 9),
        ("BC", 1, 1) if narrow else ("BC", 2, 8), ("B", 3, 9)])
    right = halves(final, reverse, [
        ("C", 2, 9), ("BC", 2, 10), ("B", 3, 9), ("AB", 6, 13)], True)
    low = 21 if narrow else 24
    for n in ((56, 57) if narrow else (53, 54)):
        checked = negative = 0
        best = None
        for extra in range(low, low+11):
            for (length, doubles), vectors in left.items():
                suffixes = right.get((n-3-length, extra-doubles), ())
                checked += len(vectors)*len(suffixes)
                if not suffixes:
                    continue
                for c1, x in vectors:
                    sparse = [(j, v) for j, v in enumerate(x) if v]
                    for c2, y in suffixes:
                        f = sum(v*y[j] for j, v in sparse)
                        if f < 0:
                            negative += 1
                            candidate = (2*(n-3)-1+extra, f, (c1+c2).strip())
                            if best is None or candidate < best:
                                best = candidate
        print(f"p={a}/{b}  n={n}  checked={checked}  negative={negative}", flush=True)
        if best:
            m, f, code = best
            x, y = counts(frontier(expand(code), a, b-a))
            require((x-y)*a*b == f, "split transfer mismatch")
            print(f"  fewest edges in this scan = {m}   {code}", flush=True)


def tiny(a, b):
    # All positive lengths on the eight stretches of the two main examples.
    # A stretch can have length at most 20 since the other seven are nonempty.
    initial, final, matrices = transfers(a, b)

    def prefixes(v, operators, symbols, reverse):
        by_length = defaultdict(list)

        def grow(x, pos, n):
            if pos == len(symbols):
                by_length[n].append([(i, y) for i, y in enumerate(x) if y] if not reverse else x)
                return
            word = symbols[pos]+"."
            for j in range(1, 21+pos-n):
                x = step(x, word[::-1] if reverse else word, operators)
                grow(x, pos+1, n+j)

        grow(v, 0, 0)
        return by_length

    left = prefixes(initial, matrices, ("AC", "C", "BC", "B"), False)
    right = prefixes(final, {c: transpose(t) for c, t in matrices.items()},
                     ("C", "BC", "B", "AB"), True)
    tested = bad = 0
    for n, xs in left.items():
        for k, ys in right.items():
            if n+k <= 27:
                tested += len(xs)*len(ys)
                for x in xs:
                    for y in ys:
                        bad += sum(t*y[i] for i, t in x) <= 0
    require(tested == 2220075, "incomplete small search")
    print(f"p={a}/{b}  11 <= n <= 30  checked={tested}  nonpositive={bad}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--p", choices=("1/2", "7/13"), default="1/2")
    parser.add_argument("--tiny", action="store_true", help="scan the eight-run family up to 30 vertices")
    options = parser.parse_args()
    numerator, denominator = map(int, options.p.split("/"))
    if options.tiny:
        tiny(numerator, denominator)
    else:
        for short in (False, True):
            scan(numerator, denominator, short)
