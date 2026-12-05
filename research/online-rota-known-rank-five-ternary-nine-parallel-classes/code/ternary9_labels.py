"""Replay actual labelled placements, then test every fifth basis by enumeration."""
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "data/stage10/census.tsv"
ORDERS = tuple(permutations(range(5)))


def scan_policy(data, host, width):
    expected = f"ROTA-TERNARY9-POLICY-v1\n{host}\n".encode()
    assert data.startswith(expected)
    data = memoryview(data)[len(expected):]
    assert len(data) % (8 + width) == 0
    policy = {}
    for i in range(0, len(data), 8 + width):
        depth = data[i]
        key = int.from_bytes(data[i + 1:i + 7], "little")
        assert data[i + 7] == 255 and (depth, key) not in policy
        policy[depth, key] = data[i + 8:i + 8 + width]
    return policy


def replay(host, path):
    row = TABLE.read_text().splitlines()[host].split()
    count = int(row[2])
    bases = [int(x) for x in row[3:3 + count]]
    basis_set = set(bases)
    elements = [tuple(1 << x for x in range(9) if b >> x & 1) for b in bases]
    policy = scan_policy(path.read_bytes(), host, count)
    rank = [max((s & b).bit_count() for b in bases) for s in range(512)]
    close = [sum(1 << x for x in range(9) if rank[s | (1 << x)] == rank[s])
             for s in range(512)]
    full_cover = 0
    for seed in range(32):
        columns = [0] * 5
        union = 0
        for depth in range(4):
            ordered = sorted(range(5), key=lambda label: (close[columns[label]], label))
            key = 0
            for label in ordered:
                key = (key << 9) | close[columns[label]]
            # The next row depends on the fixed labels and current placements.
            arrival = (seed if seed < 4 else seed + sum((j + 1) * s
                       for j, s in enumerate(columns))) % count
            row = elements[arrival]
            union |= bases[arrival]
            move = ORDERS[policy[depth, key][arrival]]
            for label, point in zip(ordered, move):
                columns[label] |= row[point]
                assert columns[label].bit_count() == rank[columns[label]] == depth + 1
        for row in elements:
            full_cover += (union | sum(row)) == 511
            assert any(all((columns[label] | row[move[label]]) in basis_set
                           for label in range(5)) for move in ORDERS)
    print(f"host={host}; labelled histories=32; fifth-basis checks={32 * count}; full nine-point union={full_cover}")


if __name__ == "__main__":
    replay(int(sys.argv[1]), Path(sys.argv[2]))
