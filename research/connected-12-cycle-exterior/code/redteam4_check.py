"""Independent exact support search for the connected-exterior review.

Usage: nice -n 10 python3 -I -B code/redteam4_check.py
"""

from itertools import accumulate, combinations, product


def pairings(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for partner in rest:
        for tail in pairings([vertex for vertex in rest if vertex != partner]):
            yield ((first, partner), *tail)


def mask(indices):
    return sum(1 << index for index in indices)


def indices(bits):
    while bits:
        lowest = bits & -bits
        yield lowest.bit_length() - 1
        bits ^= lowest


def instances():
    for first_positions in combinations(range(12), 6):
        selected = set(first_positions)
        prefixes = (0, *accumulate(1 if i in selected else -1 for i in range(12)))
        if max(prefixes) - min(prefixes) <= 2:
            yield tuple(int(i not in selected) for i in range(12))


def incompatible_rows(order, prefixes):
    # A line p + t*q + x = 0 excludes a pair (scale t, starting value x).
    forbidden = [
        [mask(i for i, (t, x) in enumerate(product(range(1, 5), repeat=2))
              if (p + t * q + x) % 5 == 0) for q in range(5)]
        for p in range(5)
    ]
    positions = tuple(zip(accumulate(1 - side for side in order), accumulate(order)))
    rows = []
    for left in prefixes:
        tables = tuple(forbidden[left[i]] for i, _ in positions)
        incompatible = []
        for state, right in enumerate(prefixes):
            blocked = 0
            for table, (_, j) in zip(tables, positions):
                blocked |= table[right[j]]
            if blocked == 0xffff:
                incompatible.append(state)
        rows.append(mask(incompatible))
    return rows


def find_bad_supports(rows, obligations):
    """Branch on the first support alone, retaining all allowed second states."""
    hits = [mask(j for j, obligation in enumerate(obligations) if (obligation >> i) & 1)
            for i in range(len(rows))]
    visited = set()

    def search(unmet, allowed):
        key = unmet, allowed
        if key in visited:
            return None
        visited.add(key)
        if any(allowed & obligation == 0 for obligation in obligations):
            return None
        if unmet == 0:
            return [], allowed
        # Any solution meets this obligation with a state preserving all
        # second-side obligations. Prefer the shortest surviving list.
        options = min(
            ([(i, allowed & rows[i]) for i in indices(obligations[j])
              if all(allowed & rows[i] & obligation for obligation in obligations)]
             for j in indices(unmet)),
            key=len,
        )
        for i, narrowed in options:
            witness = search(unmet & ~hits[i], narrowed)
            if witness is not None:
                return [i, *witness[0]], witness[1]
        return None

    witness = search((1 << len(obligations)) - 1, (1 << len(rows)) - 1)
    return witness, len(visited)


def main():
    boundaries = [(*prefix, 1) for prefix in product(range(1, 5), repeat=5)
                  if (sum(prefix) + 1) % 5 == 0]
    prefixes = [tuple(value % 5 for value in (0, *accumulate(boundary)))
                for boundary in boundaries]
    obligations = [mask(i for i, boundary in enumerate(boundaries)
                        if all((boundary[u] + boundary[v]) % 5 == 0 for u, v in pairing))
                   for pairing in pairings(list(range(6)))]
    assert len(boundaries) == 205 and len(set(obligations)) == 15
    assert {obligation.bit_count() for obligation in obligations} == {16}

    # A model really is returned when every pair is incompatible.
    full = (1 << len(boundaries)) - 1
    control, _ = find_bad_supports([full] * len(boundaries), obligations)
    assert control is not None
    assert all(mask(control[0]) & goal and control[1] & goal for goal in obligations)
    print("SAT control: all-incompatible relation produced two hitting supports", flush=True)

    checked = 0
    largest_search = 0
    totals = {}
    for order in instances():
        rows = incompatible_rows(order, prefixes)
        model, explored = find_bad_supports(rows, obligations)
        if model is not None:
            raise AssertionError((order, model))
        word = "".join(map(str, order))
        totals[word] = sum(row.bit_count() for row in rows), explored
        largest_search = max(largest_search, explored)
        checked += 1
    assert checked == 126
    print(f"UNSAT: checked {checked} labelled words directly; max memo states={largest_search}")
    remaining = set(totals)
    while remaining:
        word = min(remaining)
        swapped = word.translate(str.maketrans("01", "10"))
        orbit = {image[i:] + image[:i] for image in (word, word[::-1], swapped, swapped[::-1])
                 for i in range(12)}
        assert orbit <= remaining
        assert {totals[image][0] for image in orbit} == {totals[word][0]}
        remaining -= orbit
        print(f"{word} labels={len(orbit)} incompatible={totals[word][0]} search={totals[word][1]}")


if __name__ == "__main__":
    main()
