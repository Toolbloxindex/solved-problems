#!/usr/bin/env python3
"""Exercise the independent replay on corrupt strategy certificates."""
import argparse
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile


def basis_points(mask):
    return [1 << i for i in range(mask.bit_length()) if mask & (1 << i)]


def bad_final_move(lines, hosts):
    """Replace a round-four reply by a legal move with no universal finish."""
    host_one = hosts[1]
    _, points, _, *bases = map(int, host_one.split())
    ground = 1 << points
    rank = [max((s & b).bit_count() for b in bases) for s in range(ground)]
    closure = [
        sum(x for x in basis_points(ground - 1) if rank[s | x] == rank[s])
        for s in range(ground)
    ]
    order = list(permutations(range(5)))
    start = lines.index("HOST 1\n") + 1
    end = lines.index("END\n", start)
    for index in range(start, end):
        height, masks, label, replies = lines[index].split()
        if height != "3" or label != "W":
            continue
        flats = [int(masks[i:i+2], 16) for i in range(0, 10, 2)]
        for row, basis in enumerate(bases):
            points = basis_points(basis)
            for perm, choice in enumerate(order):
                items = [points[i] for i in choice]
                if any(flat & item for flat, item in zip(flats, items)):
                    continue
                terminal = [closure[flat | item] for flat, item in zip(flats, items)]
                if any(
                    not any(
                        all(not (point & flat) for point, flat in zip(assign, terminal))
                        for assign in permutations(basis_points(last))
                    )
                    for last in bases
                ):
                    return (
                        index, f"3 {masks} W {replies[:2*row]}{perm:02x}{replies[2*row+2:]}\n",
                        f"flats={masks} row={row} replacement={perm}",
                    )
    raise RuntimeError("no locally legal, globally losing test move found")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("hosts", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("scratch", type=Path)
    args = parser.parse_args()
    hosts = args.hosts.read_text(encoding="ascii").splitlines()
    # Read only hosts 0 and 1, which suffice for every corrupt stream.
    lines = []
    with args.certificate.open(encoding="ascii") as source:
        for line in source:
            if line == "HOST 2\n":
                break
            lines.append(line)
    root = 2
    assert lines[root] == "0 0000000000 W 00\n"
    position, illegal_future, details = bad_final_move(lines, hosts)
    print("globally losing rank-valid move:", details, flush=True)
    cases = [
        ("magic", 0, "CORRUPT\n", "file header"),
        ("omitted reply", root, "0 0000000000 W 0000\n", "wrong number of replies"),
        ("bad permutation", root, "0 0000000000 W 78\n", "invalid permutation"),
        ("duplicate", root, lines[root] * 2, "duplicate position"),
        ("missing reachable position", root + 1, "", "missing required position"),
        ("false losing root", root, "0 0000000000 L 0\n", "wrong polarity at successor"),
        ("legal move with failing future", position, illegal_future, "last basis matching disagrees"),
    ]
    with tempfile.TemporaryDirectory(dir=args.scratch) as name:
        path = Path(name) / "corrupt.txt"
        for label, index, line, message in cases:
            path.write_text("".join(lines[:index] + [line] + lines[index+1:]), encoding="ascii")
            run = subprocess.run(
                [str(args.checker.resolve()), str(args.hosts), str(path)],
                capture_output=True, text=True, check=False,
            )
            if run.returncode != 1 or message not in run.stderr:
                raise RuntimeError(f"unexpected response to {label}: {run.returncode}, {run.stderr}")
            print(f"{label} rejected: {run.stderr.strip()}")


if __name__ == "__main__":
    main()
