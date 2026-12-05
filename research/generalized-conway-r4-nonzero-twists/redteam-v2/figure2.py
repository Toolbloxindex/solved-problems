"""Transcribe GP Figure 2 left using its exterior wires and two-strand braids."""
import json
from pathlib import Path
import sys

# Ports are in counterclockwise order, with physical coordinates on the page.
NW, SW, SE, NE = range(4)
# A through D are the lower boxes from left to right, and T is the upper box.
WIRES = (
    (("A", NW), ("T", NW)), (("T", NE), ("D", NE)),
    (("A", NE), ("B", NW)), (("B", NE), ("T", SW)),
    (("T", SE), ("C", NW)), (("C", NE), ("D", NW)),
    (("A", SE), ("B", SW)), (("B", SE), ("C", SW)),
    (("C", SE), ("D", SW)), (("D", SE), ("A", SW)),
)


def derive(n, r=3, mirror=False):
    """Expand the wires and label the arcs in the order of the knot traversal."""
    boxes = dict(A=r+1, B=-r, C=-r-1, D=r, T=2*n)
    over = []
    port_to_dart = {}
    connection = {}

    def join(a, b):
        assert a not in connection and b not in connection
        connection[a], connection[b] = b, a

    for name, twist in boxes.items():
        first = len(over)
        # Figure 1 left shows the +2 upper box for C_(2,1) with NE--SW over.
        over.extend([((twist > 0) != mirror)] * abs(twist))
        for crossing in range(first, len(over) - 1):
            join(4*crossing + SW, 4*(crossing+1) + NW)
            join(4*crossing + SE, 4*(crossing+1) + NE)
        for port in (NW, NE, SW, SE):
            end_crossing = first if port in (NW, NE) else len(over) - 1
            port_to_dart[name, port] = 4*end_crossing + port

    for a, b in WIRES:
        join(port_to_dart[a], port_to_dart[b])

    arc = {}
    under_in = {}
    over_in = {}
    start = port_to_dart["A", NW]
    current = start
    for label in range(2*len(over)):
        assert current not in arc
        crossing, slot = divmod(current, 4)
        arc[current] = arc[connection[current]] = label
        table = over_in if slot % 2 == int(over[crossing]) else under_in
        assert crossing not in table
        table[crossing] = slot
        current = connection[current ^ 2]
    assert current == start
    for crossing in range(2*(2*r+1), len(over)):
        # Each twist crossing is entered once from the top and once from the bottom.
        assert (under_in[crossing] in (NW, NE)) != (over_in[crossing] in (NW, NE))
    pd = []
    signs = []
    for crossing, begin in sorted(under_in.items()):
        pd.append([arc[4*crossing + (begin + i) % 4] for i in range(4)])
        signs.append(1 if (over_in[crossing] - begin) % 4 == 3 else -1)
    return pd, signs


def adjacency(pd):
    slots = {}
    for crossing, row in enumerate(pd):
        for slot, edge in enumerate(row):
            slots.setdefault(edge, []).append(4*crossing + slot)
    assert all(len(ends) == 2 for ends in slots.values())
    return {a: b for ends in slots.values() for a, b in (ends, ends[::-1])}


def planar_matches(left, right):
    """Compare the cyclic order and the over/under pairing, allowing knot reversal."""
    a, b = adjacency(left), adjacency(right)
    size = len(left)
    assert size == len(right)
    for image in range(0, 4*size, 2):
        assigned = {}
        used = set()
        queue = [(0, image)]
        while queue:
            old_dart, new_dart = queue.pop()
            old_cross, old_slot = divmod(old_dart, 4)
            new_cross, new_slot = divmod(new_dart, 4)
            rotation = (new_slot - old_slot) % 4
            if old_cross in assigned:
                if assigned[old_cross] != (new_cross, rotation):
                    break
                continue
            if new_cross in used or rotation % 2:
                break
            if (old_cross < 14) != (new_cross < 14):
                break
            assigned[old_cross] = (new_cross, rotation)
            used.add(new_cross)
            queue.extend(
                (a[4*old_cross + i], b[4*new_cross + (i + rotation) % 4])
                for i in range(4)
            )
        else:
            assert len(assigned) == size
            return True
    return False


def main():
    frozen, output = map(Path, sys.argv[1:])
    for row in json.loads(frozen.read_text()):
        n = row["n"]
        pd, signs = derive(n, mirror=n > 0)
        assert planar_matches(pd, row["pd"]), n
        assert signs[:14].count(-1) == 7
        assert signs[14:] == [1] * (2*abs(n))
        # The input is independently ordered and labelled.
        if n in (-1, 2):
            (output / f'{row["id"]}.pd').write_text(
                "".join(" ".join(map(str, crossing)) + "\n" for crossing in pd)
            )
        other, _ = derive(-n, mirror=n < 0)
        assert planar_matches(other, row["pd"])
        print(row["id"], "".join("+" if s > 0 else "-" for s in signs),
              "matches; opposite sign gives the mirror")


if __name__ == "__main__":
    main()
