"""Replay the integer calculations in the sparse mixed-list proof."""



def ceiling(numerator, denominator):
    return -(-numerator // denominator)


def advance(order, transition):
    offset, denominator = {
        "BB": (21, 8),
        "BN": (25, 8),
        "NN": (35, 10),
    }[transition]
    return order + ceiling(order + offset, denominator)


def minimum_for_path(radius, first_odd):
    """Use the unscaled inequalities for a prescribed first odd radius."""
    order = 6
    for step in range(1, radius):
        planar_deficit = 8 if step < first_odd else 10
        next_deficit = 8 if step + 1 < first_odd else 10
        if step < first_odd:
            excess = ceiling(2 * (order + 1) - planar_deficit, 8)
        else:
            excess = ceiling(3 * order + 5 - 2 * planar_deficit, 15)
        increment = ceiling(planar_deficit + next_deficit + 2 * excess - 4, 4)
        order += increment
    return order


def main():
    bipartite, nonbipartite = 6, None
    rows = []
    for radius in range(1, 21):
        assert bipartite == minimum_for_path(radius, radius + 1)
        if nonbipartite is not None:
            assert nonbipartite == min(
                minimum_for_path(radius, first_odd)
                for first_odd in range(2, radius + 1)
            )
        smallest = min(bipartite, nonbipartite or bipartite)
        assert smallest * 10 ** (radius - 1) >= 6 * 11 ** (radius - 1)
        rows.append((radius, bipartite, nonbipartite, smallest))
        next_odd = advance(bipartite, "BN")
        if nonbipartite is not None:
            next_odd = min(next_odd, advance(nonbipartite, "NN"))
        bipartite, nonbipartite = advance(bipartite, "BB"), next_odd

    assert rows[1] == (2, 10, 10, 10)
    assert rows[14] == (15, 135, 123, 123)
    print("radius  bipartite  nonbipartite  minimum  guaranteed_order")
    for radius, bipartite, nonbipartite, smallest in rows:
        print(radius, bipartite, nonbipartite, smallest, smallest - 1)
    x_needed = ceiling(rows[14][3] + 45, 5)
    assert x_needed == 34

    # The nonempty singleton side needs at least ceil((t + 4) / 2) neighbors.
    candidates = [t for t in range(1, 31) if 4 * t >= 45 + ceiling(t + 4, 2)]
    assert candidates[0] == 14
    print(f"15-sparse: at least {x_needed} three-list vertices in a counterexample")
    print(f"5-sparse: at least {candidates[0]} original singleton components")


if __name__ == "__main__":
    main()
